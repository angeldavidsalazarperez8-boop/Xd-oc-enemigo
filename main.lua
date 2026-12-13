--!strict
-- Asistente de Líneas de Jugada (GUI arrastrable + minimizar/abrir + lectura de tablero + motor local rápido)

local Players = game:GetService("Players")
local ReplicatedStorage = game:GetService("ReplicatedStorage")
local HttpService = game:GetService("HttpService")
local UserInputService = game:GetService("UserInputService")

local lp = Players.LocalPlayer
local playerGui = lp:WaitForChild("PlayerGui")
local env = (type(getgenv) == "function" and getgenv()) or _G

-- Evitar duplicados
if playerGui:FindFirstChild("ChessLinesAssistantGui") then
	playerGui.ChessLinesAssistantGui:Destroy()
end

-- Detección de modo/juego desde ReplicatedStorage / PlayerScripts
local ChessFolder = ReplicatedStorage:FindFirstChild("Chess")
local ChessSharedFolder = ReplicatedStorage:FindFirstChild("ChessShared")
local ChessRemotesFolder = ReplicatedStorage:FindFirstChild("ChessRemotes")
local CkConnectionsFolder = ReplicatedStorage:FindFirstChild("Connections")
local CkModulesFolder = ReplicatedStorage:FindFirstChild("Modules")

local IS_ROCHESS = ReplicatedStorage:FindFirstChild("ChessClient") ~= nil
	and ReplicatedStorage.ChessClient:FindFirstChild("App") ~= nil
local IS_CHESSBLOX = (not IS_ROCHESS)
	and ChessSharedFolder ~= nil
	and ChessRemotesFolder ~= nil
	and ChessSharedFolder:FindFirstChild("ChessEngine") ~= nil
local IS_CHESS_COOKIE = (not IS_ROCHESS)
	and (not IS_CHESSBLOX)
	and CkConnectionsFolder ~= nil
	and CkModulesFolder ~= nil
	and CkModulesFolder:FindFirstChild("Board") ~= nil

local Engine: any = nil
local App: any = nil
local CdBoardView: any = nil
local CbEngine: any = nil
local CbRemotes: any = nil
local CK: any = { lastScan = 0 }

if IS_ROCHESS then
	local rc = ReplicatedStorage:WaitForChild("ChessClient")
	Engine = require((ChessFolder or ReplicatedStorage:WaitForChild("Chess")):WaitForChild("Engine"))
	App = require(rc:WaitForChild("App"))
elseif IS_CHESSBLOX then
	CbEngine = require((ChessSharedFolder :: Instance):WaitForChild("ChessEngine"))
	CbRemotes = ChessRemotesFolder
elseif IS_CHESS_COOKIE then
	CK.connections = CkConnectionsFolder
	CK.boardMod = require((CkModulesFolder :: Instance):WaitForChild("Board"))
else
	local ps = lp:FindFirstChildOfClass("PlayerScripts") or lp:FindFirstChild("PlayerScripts") or lp:WaitForChild("PlayerScripts", 15)
	local cc = (ps :: Instance):WaitForChild("ChessClient")
	Engine = require((ChessFolder or ReplicatedStorage:WaitForChild("Chess")):WaitForChild("Engine"))
	CdBoardView = require(cc:WaitForChild("BoardView"))
end

local CFG = {
	HintEnabled = true,
	ShowTop2Arrow = false,
	MaxDepth = 4,
	TimeBudgetSec = 0.25,
	HintColor = Color3.fromRGB(255, 145, 0),
	FromColor = Color3.fromRGB(52, 211, 153),
	ToColor = Color3.fromRGB(255, 145, 0),
	Top2Color = Color3.fromRGB(56, 189, 248),
}

local alive = true
local BoardViewInstance: any = nil
local hintGui: Frame? = nil
local hintResizeConn: RBXScriptConnection? = nil
local currentHintResult: any = nil
local Cb3DHintFolder: Folder? = nil
local CbTablesMap: any = nil
local CbMySeat: any = nil
local CbBoard2DApi: BindableFunction? = nil
local lastGcScanAt = 0
local lastCbScanAt = 0
local last3DKey: string? = nil

local getUpvaluesFn = env.getupvalues or getupvalues or (type(debug) == "table" and debug.getupvalues or nil)
local getConnectionsFn = env.getconnections or getconnections

local PIECE_CODES = { [1] = "P", [2] = "N", [3] = "B", [4] = "R", [5] = "Q", [6] = "K" }
local PIECE_VALUES = { [1] = 100, [2] = 320, [3] = 330, [4] = 500, [5] = 900, [6] = 20000 }
local ID_TO_PROMO = { [2] = "N", [3] = "B", [4] = "R", [5] = "Q" }
local ALLOWED_ROCHESS_KINDS: { [string]: boolean } = { online = true, bot = true, puzzle = true, rush = true }

local PST_KNIGHT = {
	-50,-40,-30,-30,-30,-30,-40,-50, -40,-20,  0,  0,  0,  0,-20,-40,
	-30,  0, 10, 15, 15, 10,  0,-30, -30,  5, 15, 20, 20, 15,  5,-30,
	-30,  0, 15, 20, 20, 15,  0,-30, -30,  5, 10, 15, 15, 10,  5,-30,
	-40,-20,  0,  5,  5,  0,-20,-40, -50,-40,-30,-30,-30,-30,-40,-50,
}
local PST_PAWN = {
	 0,  0,  0,  0,  0,  0,  0,  0,  50, 50, 50, 50, 50, 50, 50, 50,
	10, 10, 20, 30, 30, 20, 10, 10,   5,  5, 10, 25, 25, 10,  5,  5,
	 0,  0,  0, 20, 20,  0,  0,  0,   5, -5,-10,  0,  0,-10, -5,  5,
	 5, 10, 10,-20,-20, 10, 10,  5,   0,  0,  0,  0,  0,  0,  0,  0,
}

type NormMove = { uci: string, from64: number, to64: number, promo: number, raw: any }
type StateSnapshot = { fen: string?, board64: { number }, turn: number, legalMoves: { NormMove }, bv: any }

local function isGuiActuallyVisible(gui: Instance?): boolean
	local cur: Instance? = gui
	while cur do
		if cur:IsA("GuiObject") then
			if not cur.Visible then return false end
		elseif cur:IsA("LayerCollector") then
			return cur.Enabled
		end
		cur = cur.Parent
	end
	return false
end

local function sq64ToAlg(sq: number): string
	return string.char(97 + (sq - 1) % 8) .. tostring((sq - 1) // 8 + 1)
end

local function algToSq64(sqStr: string): number?
	if #sqStr ~= 2 then return nil end
	local f = string.byte(sqStr, 1) - 97
	local r = tonumber(string.sub(sqStr, 2, 2))
	if not r or f < 0 or f > 7 or r < 1 or r > 8 then return nil end
	return (r - 1) * 8 + f + 1
end

-- ============================================================================
-- 1. MOTOR LOCAL RÁPIDO (ALFA-BETA + QUIESCENCE + ORDENAMIENTO)
-- ============================================================================
local Engine64 = (function()
	local KNIGHT_OFFS = { { -2, -1 }, { -2, 1 }, { -1, -2 }, { -1, 2 }, { 1, -2 }, { 1, 2 }, { 2, -1 }, { 2, 1 } }
	local KING_OFFS = { { -1, -1 }, { 0, -1 }, { 1, -1 }, { -1, 0 }, { 1, 0 }, { -1, 1 }, { 0, 1 }, { 1, 1 } }
	local ORTHO_DIRS = { { 1, 0 }, { -1, 0 }, { 0, 1 }, { 0, -1 } }
	local DIAG_DIRS = { { 1, 1 }, { 1, -1 }, { -1, 1 }, { -1, -1 } }
	local ALL_DIRS = { { 1, 0 }, { -1, 0 }, { 0, 1 }, { 0, -1 }, { 1, 1 }, { 1, -1 }, { -1, 1 }, { -1, -1 } }
	local PROMO_LETTERS = { [2] = "n", [3] = "b", [4] = "r", [5] = "q" }

	local function parseFenMeta(fen: string?): (number, number)
		local castle, epSq = 0, 0
		if type(fen) ~= "string" then return 0, 0 end
		local parts = string.split(fen, " ")
		local c = parts[3]
		if c and c ~= "-" then
			if c:find("K", 1, true) then castle += 1 end
			if c:find("Q", 1, true) then castle += 2 end
			if c:find("k", 1, true) then castle += 4 end
			if c:find("q", 1, true) then castle += 8 end
		end
		local ep = parts[4]
		if ep and ep ~= "-" then epSq = algToSq64(ep) or 0 end
		return castle, epSq
	end

	local function findKing(b: { number }, side: number): number
		local target = side * 6
		for i = 1, 64 do
			if b[i] == target then return i end
		end
		return 0
	end

	local function isAttacked(b: { number }, sq: number, bySide: number): boolean
		if sq < 1 or sq > 64 then return false end
		local f, r = (sq - 1) % 8, (sq - 1) // 8
		local pRank = r - bySide
		if pRank >= 0 and pRank <= 7 then
			if f > 0 and b[pRank * 8 + f] == bySide then return true end
			if f < 7 and b[pRank * 8 + f + 2] == bySide then return true end
		end
		local kn = bySide * 2
		for _, d in ipairs(KNIGHT_OFFS) do
			local nf, nr = f + d[1], r + d[2]
			if nf >= 0 and nf <= 7 and nr >= 0 and nr <= 7 and b[nr * 8 + nf + 1] == kn then return true end
		end
		local kg = bySide * 6
		for _, d in ipairs(KING_OFFS) do
			local nf, nr = f + d[1], r + d[2]
			if nf >= 0 and nf <= 7 and nr >= 0 and nr <= 7 and b[nr * 8 + nf + 1] == kg then return true end
		end
		local rk, qn = bySide * 4, bySide * 5
		for _, d in ipairs(ORTHO_DIRS) do
			local nf, nr = f + d[1], r + d[2]
			while nf >= 0 and nf <= 7 and nr >= 0 and nr <= 7 do
				local p = b[nr * 8 + nf + 1]
				if p ~= 0 then
					if p == rk or p == qn then return true end
					break
				end
				nf += d[1]; nr += d[2]
			end
		end
		local bs = bySide * 3
		for _, d in ipairs(DIAG_DIRS) do
			local nf, nr = f + d[1], r + d[2]
			while nf >= 0 and nf <= 7 and nr >= 0 and nr <= 7 do
				local p = b[nr * 8 + nf + 1]
				if p ~= 0 then
					if p == bs or p == qn then return true end
					break
				end
				nf += d[1]; nr += d[2]
			end
		end
		return false
	end

	local function makeMove(b: { number }, castle: number, epSq: number, mv: any): (any, number, number)
		local f, t, promo = mv.from64, mv.to64, mv.promo or 0
		local moved = b[f] or 0
		local captured = b[t] or 0
		local epCapSq, rookFrom, rookTo, oldRook = 0, 0, 0, 0
		local turn = moved > 0 and 1 or -1

		if math.abs(moved) == 1 and t == epSq and captured == 0 then
			epCapSq = t - 8 * turn
			captured = b[epCapSq] or 0
			b[epCapSq] = 0
		elseif math.abs(moved) == 6 and math.abs(t - f) == 2 then
			if t > f then rookFrom, rookTo = t + 1, t - 1 else rookFrom, rookTo = t - 2, t + 1 end
			oldRook = b[rookFrom] or 0
			b[rookTo] = oldRook
			b[rookFrom] = 0
		end

		b[f] = 0
		b[t] = (promo ~= 0) and (turn * promo) or moved

		local newCastle = castle
		if newCastle ~= 0 then
			if f == 5 then newCastle = bit32.band(newCastle, 12)
			elseif f == 8 or t == 8 then newCastle = bit32.band(newCastle, 14)
			elseif f == 1 or t == 1 then newCastle = bit32.band(newCastle, 13) end
			if f == 61 then newCastle = bit32.band(newCastle, 3)
			elseif f == 64 or t == 64 then newCastle = bit32.band(newCastle, 11)
			elseif f == 57 or t == 57 then newCastle = bit32.band(newCastle, 7) end
		end
		local newEp = (math.abs(moved) == 1 and math.abs(t - f) == 16) and ((f + t) // 2) or 0
		return { f = f, t = t, m = moved, c = captured, ep = epCapSq, rf = rookFrom, rt = rookTo, rk = oldRook }, newCastle, newEp
	end

	local function unmakeMove(b: { number }, u: any)
		b[u.f] = u.m
		b[u.t] = (u.ep == 0) and u.c or 0
		if u.ep ~= 0 then b[u.ep] = u.c end
		if u.rf ~= 0 then b[u.rf] = u.rk; b[u.rt] = 0 end
	end

	local function legalMoves(b: { number }, turn: number, castle: number, epSq: number, skipUci: boolean?): { NormMove }
		local pseudo: { any } = {}
		local opp = -turn
		local promoRanks = { 5, 4, 3, 2 }

		local function addPseudo(f: number, t: number, pr: number)
			local uci = skipUci and "" or (sq64ToAlg(f) .. sq64ToAlg(t) .. (PROMO_LETTERS[pr] or ""))
			table.insert(pseudo, { uci = uci, from64 = f, to64 = t, promo = pr, raw = nil })
		end

		for sq = 1, 64 do
			local p = b[sq] or 0
			if p ~= 0 and (p > 0) == (turn > 0) then
				local ap = math.abs(p)
				local f, r = (sq - 1) % 8, (sq - 1) // 8
				if ap == 1 then
					local nr = r + turn
					if nr >= 0 and nr <= 7 then
						local fwd = nr * 8 + f + 1
						local isPromo = (nr == 7 or nr == 0)
						if b[fwd] == 0 then
							if isPromo then
								for _, pr in ipairs(promoRanks) do addPseudo(sq, fwd, pr) end
							else
								addPseudo(sq, fwd, 0)
								if (turn == 1 and r == 1) or (turn == -1 and r == 6) then
									local fwd2 = (nr + turn) * 8 + f + 1
									if b[fwd2] == 0 then addPseudo(sq, fwd2, 0) end
								end
							end
						end
						for _, df in ipairs({ -1, 1 }) do
							local nf = f + df
							if nf >= 0 and nf <= 7 then
								local capSq = nr * 8 + nf + 1
								local target = b[capSq] or 0
								if (target ~= 0 and (target > 0) ~= (turn > 0)) or (epSq ~= 0 and capSq == epSq) then
									if isPromo then
										for _, pr in ipairs(promoRanks) do addPseudo(sq, capSq, pr) end
									else
										addPseudo(sq, capSq, 0)
									end
								end
							end
						end
					end
				elseif ap == 2 or ap == 6 then
					for _, d in ipairs(ap == 2 and KNIGHT_OFFS or KING_OFFS) do
						local nf, nr = f + d[1], r + d[2]
						if nf >= 0 and nf <= 7 and nr >= 0 and nr <= 7 then
							local tSq = nr * 8 + nf + 1
							local target = b[tSq] or 0
							if target == 0 or (target > 0) ~= (turn > 0) then
								addPseudo(sq, tSq, 0)
							end
						end
					end
					if ap == 6 then
						if turn == 1 and sq == 5 then
							if bit32.band(castle, 1) ~= 0 and b[6] == 0 and b[7] == 0 and b[8] == 4
								and not isAttacked(b, 5, opp) and not isAttacked(b, 6, opp) and not isAttacked(b, 7, opp) then
								addPseudo(5, 7, 0)
							end
							if bit32.band(castle, 2) ~= 0 and b[4] == 0 and b[3] == 0 and b[2] == 0 and b[1] == 4
								and not isAttacked(b, 5, opp) and not isAttacked(b, 4, opp) and not isAttacked(b, 3, opp) then
								addPseudo(5, 3, 0)
							end
						elseif turn == -1 and sq == 61 then
							if bit32.band(castle, 4) ~= 0 and b[62] == 0 and b[63] == 0 and b[64] == -4
								and not isAttacked(b, 61, opp) and not isAttacked(b, 62, opp) and not isAttacked(b, 63, opp) then
								addPseudo(61, 63, 0)
							end
							if bit32.band(castle, 8) ~= 0 and b[60] == 0 and b[59] == 0 and b[58] == 0 and b[57] == -4
								and not isAttacked(b, 61, opp) and not isAttacked(b, 60, opp) and not isAttacked(b, 59, opp) then
								addPseudo(61, 59, 0)
							end
						end
					end
				else
					local dirs = (ap == 3 and DIAG_DIRS) or (ap == 4 and ORTHO_DIRS) or ALL_DIRS
					for _, d in ipairs(dirs) do
						local nf, nr = f + d[1], r + d[2]
						while nf >= 0 and nf <= 7 and nr >= 0 and nr <= 7 do
							local tSq = nr * 8 + nf + 1
							local target = b[tSq] or 0
							if target == 0 then
								addPseudo(sq, tSq, 0)
							else
								if (target > 0) ~= (turn > 0) then addPseudo(sq, tSq, 0) end
								break
							end
							nf += d[1]; nr += d[2]
						end
					end
				end
			end
		end

		local out: { NormMove } = {}
		for _, mv in ipairs(pseudo) do
			local u = makeMove(b, castle, epSq, mv)
			local kSq = findKing(b, turn)
			local safe = (kSq == 0) or not isAttacked(b, kSq, opp)
			unmakeMove(b, u)
			if safe then table.insert(out, mv) end
		end
		return out
	end

	local function evalStatic(b: { number }, sideToMove: number): number
		local score = 0
		for sq = 1, 64 do
			local p = b[sq] or 0
			if p ~= 0 then
				local absP = math.abs(p)
				local val = PIECE_VALUES[absP] or 0
				local f = (sq - 1) % 8
				local r = (sq - 1) // 8
				local pstIdx = (p > 0) and ((7 - r) * 8 + f + 1) or (r * 8 + f + 1)
				if absP == 1 then
					val += PST_PAWN[pstIdx] or 0
				elseif absP == 2 then
					val += PST_KNIGHT[pstIdx] or 0
				elseif absP == 3 or absP == 5 then
					val += ((3.5 - math.abs(f - 3.5)) + (3.5 - math.abs(r - 3.5))) * 3
				end
				score += (p > 0) and val or -val
			end
		end
		return score * sideToMove
	end

	local function search(boardIn: { number }, turn: number, fen: string?, legals: { NormMove }, maxDepth: number, timeBudgetSec: number): (NormMove?, number)
		local castle, epSq = parseFenMeta(fen)
		local b = table.clone(boardIn)
		local deadline = os.clock() + timeBudgetSec
		local sliceStart = os.clock()
		local nodes = 0
		local aborted = false

		local function checkBudget(): boolean
			nodes += 1
			local now = os.clock()
			if now > deadline then aborted = true; return true end
			if nodes % 6 == 0 and (now - sliceStart) >= 0.002 then
				task.wait()
				sliceStart = os.clock()
				if os.clock() > deadline or not alive then aborted = true; return true end
			end
			return false
		end

		local function orderMoves(mvs: { NormMove }, onlyTactical: boolean): { NormMove }
			local scored = {}
			for _, m in ipairs(mvs) do
				local cap = math.abs(b[m.to64] or 0)
				local promo = m.promo or 0
				if not onlyTactical or cap > 0 or promo > 0 then
					local att = math.abs(b[m.from64] or 0)
					local sc = (cap > 0 and (10000 + cap * 100 - att) or 0) + (promo * 500)
					table.insert(scored, { m = m, s = sc })
				end
			end
			table.sort(scored, function(x, y) return x.s > y.s end)
			local out = table.create(#scored)
			for i, e in ipairs(scored) do out[i] = e.m end
			return out
		end

		local function quiesce(cSide: number, cCastle: number, cEp: number, alpha: number, beta: number, qply: number): number
			if checkBudget() then return alpha end
			local stand = evalStatic(b, cSide)
			if stand >= beta then return beta end
			if stand > alpha then alpha = stand end
			if qply >= 3 then return alpha end

			local tacs = orderMoves(legalMoves(b, cSide, cCastle, cEp, true), true)
			for i = 1, math.min(8, #tacs) do
				local m = tacs[i]
				local u, nc, nep = makeMove(b, cCastle, cEp, m)
				local sc = -quiesce(-cSide, nc, nep, -beta, -alpha, qply + 1)
				unmakeMove(b, u)
				if aborted then return alpha end
				if sc >= beta then return beta end
				if sc > alpha then alpha = sc end
			end
			return alpha
		end

		local function ab(cSide: number, cCastle: number, cEp: number, depth: number, alpha: number, beta: number, ply: number, preLegals: { NormMove }?): (number, NormMove?)
			if checkBudget() then return alpha, nil end
			local mvs = preLegals or legalMoves(b, cSide, cCastle, cEp, true)
			if #mvs == 0 then
				local kSq = findKing(b, cSide)
				return (kSq ~= 0 and isAttacked(b, kSq, -cSide)) and (-90000 + ply) or 0, nil
			end
			if depth <= 0 then
				return quiesce(cSide, cCastle, cEp, alpha, beta, 0), nil
			end
			local bestMv: NormMove? = nil
			local ordered = orderMoves(mvs, false)
			local branchCap = (ply == 0) and #ordered or math.min(24, #ordered)
			for i = 1, branchCap do
				local m = ordered[i]
				local u, nc, nep = makeMove(b, cCastle, cEp, m)
				local sc = -ab(-cSide, nc, nep, depth - 1, -beta, -alpha, ply + 1, nil)
				unmakeMove(b, u)
				if aborted then return alpha, bestMv end
				if sc > alpha then alpha = sc; bestMv = m end
				if alpha >= beta then break end
			end
			return alpha, bestMv
		end

		local rootLegals = (#legals > 0) and legals or legalMoves(b, turn, castle, epSq)
		if #rootLegals == 0 then return nil, 0 end

		local bestMv: NormMove? = rootLegals[1]
		local bestScore = 0
		for d = 1, maxDepth do
			aborted = false
			local sc, mv = ab(turn, castle, epSq, d, -100000, 100000, 0, rootLegals)
			if aborted then break end
			if mv then bestMv = mv; bestScore = sc end
		end
		return bestMv, bestScore
	end

	return {
		parseFenMeta = parseFenMeta,
		legalMoves = legalMoves,
		search = search,
	}
end)()

-- ============================================================================
-- 2. LECTURA DE TABLERO Y TURNO
-- ============================================================================
local CK_PIECE_IDS = { Pawn = 1, Knight = 2, Bishop = 3, Rook = 4, Queen = 5, King = 6 }

local function scanCbControllers(force: boolean?)
	local now = os.clock()
	if not force and (now - lastCbScanAt) < 1.5 then return end
	lastCbScanAt = now

	if not CbBoard2DApi then
		local api = playerGui:FindFirstChild("Board2DApi")
		if api and api:IsA("BindableFunction") then CbBoard2DApi = api end
	end
	if (not CbTablesMap or not CbMySeat) and CbRemotes and type(getConnectionsFn) == "function" and type(getUpvaluesFn) == "function" then
		local ts = CbRemotes:FindFirstChild("TableState")
		if ts and ts:IsA("RemoteEvent") then
			local okC, conns = pcall(getConnectionsFn, ts.OnClientEvent)
			if okC and type(conns) == "table" then
				for _, conn in ipairs(conns) do
					local fn = conn.Function
					if type(fn) == "function" then
						local okU, ups = pcall(getUpvaluesFn, fn)
						if okU and type(ups) == "table" then
							if type(ups[1]) == "table" then CbTablesMap = ups[1] end
							if type(ups[3]) == "table" then CbMySeat = ups[3] end
							break
						end
					end
				end
			end
		end
	end
end

local function scanCk(force: boolean?)
	local now = os.clock()
	if not force and CK.matchClient and (now - (CK.lastScan or 0)) < 1.5 then return end
	CK.lastScan = now
	if not CK.matchClient then
		local cli = playerGui:FindFirstChild("Client")
		local mc = cli and cli:FindFirstChild("MatchClient")
		if mc and mc:IsA("ModuleScript") then
			local ok, mod = pcall(require, mc)
			if ok and type(mod) == "table" then CK.matchClient = mod end
		end
	end
end

local function ckToSq64(x: number, y: number): number
	return (y - 1) * 8 + (9 - x)
end

local function ckFromSq64(sq64: number): (number, number)
	return 9 - ((sq64 - 1) % 8 + 1), (sq64 - 1) // 8 + 1
end

local function ckGetMatch(): any
	local mc = CK.matchClient
	if not mc or type(mc.isInMatch) ~= "function" then return nil end
	local ok, inM = pcall(mc.isInMatch)
	if not ok or not inM then return nil end
	local cm = mc.currentMatch
	if type(cm) ~= "table" or not cm.boardExists or cm.gameEnded then return nil end
	return cm
end

local function ckGetMyTeam(cm: any): boolean?
	if type(cm) ~= "table" then return nil end
	if type(cm.players) == "table" then
		if cm.players[true] == lp then return true end
		if cm.players[false] == lp then return false end
	end
	if cm.mode == "sunfish" and type(cm.botInfo) == "table" and cm.botInfo.team ~= nil then
		return not cm.botInfo.team
	end
	return nil
end

local function ckReadBoard64(cm: any): { number }
	local b = table.create(64, 0)
	local contents = cm.contents and cm.contents[1]
	if type(contents) == "table" then
		for x = 1, 8 do
			local col = contents[x]
			if type(col) == "table" then
				for y = 1, 8 do
					local p = col[y]
					if type(p) == "table" then
						local pName = (typeof(p.object) == "Instance" and p.object.Name) or tostring(p.object or "")
						local id = CK_PIECE_IDS[pName]
						if id then b[ckToSq64(x, y)] = (p.team == false) and -id or id end
					end
				end
			end
		end
	end
	return b
end

local function scanControllers(force: boolean?)
	if IS_ROCHESS then
		if App and App.board then BoardViewInstance = App.board end
		return
	end
	if IS_CHESSBLOX then
		scanCbControllers(force)
		return
	end
	if IS_CHESS_COOKIE then
		scanCk(force)
		return
	end

	local now = os.clock()
	if not force and BoardViewInstance and type(BoardViewInstance.state) == "table" and (now - lastGcScanAt) < 2.0 then
		return
	end
	lastGcScanAt = now
	if type(getgc) ~= "function" then return end

	local ok, gcList = pcall(getgc, true)
	if not ok or type(gcList) ~= "table" then return end
	for _, obj in ipairs(gcList) do
		if type(obj) == "table" and rawget(obj, "cells") and rawget(obj, "state") and getmetatable(obj) == CdBoardView then
			if typeof(obj.frame) == "Instance" and isGuiActuallyVisible(obj.frame) then
				BoardViewInstance = obj
				break
			end
			BoardViewInstance = BoardViewInstance or obj
		end
	end
end

local function isMyTurn(): boolean
	scanControllers(false)
	if IS_ROCHESS then
		local s = App and App.session
		if not s or not ALLOWED_ROCHESS_KINDS[s.kind] or s.over then return false end
		if s.myColor ~= 1 and s.myColor ~= -1 then return false end
		return s.engine and s.engine.side == s.myColor or false
	end
	if IS_CHESSBLOX then
		if not CbTablesMap or not CbMySeat then return false end
		local tid = tonumber(CbMySeat.tableId) or 0
		local tbl = tid > 0 and (CbTablesMap[tid] or CbTablesMap[tostring(tid)]) or nil
		local d = tbl and tbl.data
		local myColor = tonumber(CbMySeat.color) or 0
		return type(d) == "table" and d.status == "playing" and (myColor == 1 or myColor == -1) and d.turn == myColor
	end
	if IS_CHESS_COOKIE then
		local cm = ckGetMatch()
		local myTeam = cm and ckGetMyTeam(cm)
		return myTeam ~= nil and cm.activeTeam == myTeam
	end
	local bv = BoardViewInstance
	if type(bv) ~= "table" or type(bv.state) ~= "table" then return false end
	return bv.side == bv.state.turn
end

local function getStateSnapshot(): StateSnapshot?
	scanControllers(false)
	if IS_ROCHESS then
		local s = App and App.session
		local eng = s and ALLOWED_ROCHESS_KINDS[s.kind] and s.engine
		if not eng or not BoardViewInstance then return nil end
		local legals: { NormMove } = {}
		for _, rawMv in ipairs(eng:legalMoves() or {}) do
			local f64, t64 = Engine.moveSquares64(rawMv)
			table.insert(legals, { uci = eng:moveToUci(rawMv), from64 = f64, to64 = t64, promo = Engine.movePromo(rawMv) or 0, raw = rawMv })
		end
		return { fen = eng:getFen(), board64 = eng:boardArray(), turn = eng.side or 1, legalMoves = legals, bv = BoardViewInstance }
	end
	if IS_CHESSBLOX then
		if not CbTablesMap or not CbMySeat then return nil end
		local tid = tonumber(CbMySeat.tableId) or 0
		local tbl = tid > 0 and (CbTablesMap[tid] or CbTablesMap[tostring(tid)]) or nil
		local d = tbl and tbl.data
		if type(d) ~= "table" or type(d.board) ~= "table" then return nil end
		local turn = tonumber(d.turn) or 1
		local castle, epSq = Engine64.parseFenMeta(nil)
		local legals = Engine64.legalMoves(d.board, turn, castle, epSq)
		return { fen = nil, board64 = d.board, turn = turn, legalMoves = legals, bv = { flipped = (tonumber(CbMySeat.color) == -1), tableRef = tbl } }
	end
	if IS_CHESS_COOKIE then
		local cm = ckGetMatch()
		if not cm then return nil end
		local b64 = ckReadBoard64(cm)
		local turn = (cm.activeTeam == false) and -1 or 1
		local castle, epSq = Engine64.parseFenMeta(nil)
		local legals = Engine64.legalMoves(b64, turn, castle, epSq)
		return { fen = nil, board64 = b64, turn = turn, legalMoves = legals, bv = { flipped = (ckGetMyTeam(cm) == false), cm = cm } }
	end
	local bv = BoardViewInstance
	if type(bv) ~= "table" or type(bv.state) ~= "table" then return nil end
	local st = bv.state
	local rawLegals = (type(bv.legal) == "table" and #bv.legal > 0) and bv.legal or (Engine.legalMoves(st) or {})
	local legals: { NormMove } = {}
	for _, rawMv in ipairs(rawLegals) do
		table.insert(legals, { uci = Engine.uci(rawMv), from64 = rawMv.from, to64 = rawMv.to, promo = rawMv.promo or 0, raw = rawMv })
	end
	local okFen, fen = pcall(Engine.toFEN, st)
	return { fen = okFen and fen or nil, board64 = st.board, turn = st.turn, legalMoves = legals, bv = bv }
end

local function solveFastMove(snap: StateSnapshot): any
	if #snap.legalMoves == 0 then return nil end
	if #snap.legalMoves == 1 then
		return { move = snap.legalMoves[1], evalText = "Forzada" }
	end
	local bestMv, score = Engine64.search(snap.board64, snap.turn, snap.fen, snap.legalMoves, CFG.MaxDepth, CFG.TimeBudgetSec)
	if not bestMv then return nil end
	local cp = (score or 0) / 100
	return {
		move = bestMv,
		evalText = (cp >= 0) and string.format("+%.2f", cp) or string.format("%.2f", cp),
	}
end

-- ============================================================================
-- 3. TRAZADO DE LÍNEAS / FLECHAS (2D Y 3D)
-- ============================================================================
local function clearCb3DHint()
	last3DKey = nil
	if Cb3DHintFolder then
		pcall(Cb3DHintFolder.Destroy, Cb3DHintFolder)
		Cb3DHintFolder = nil
	end
end

local function clearHint()
	currentHintResult = nil
	if hintResizeConn then hintResizeConn:Disconnect(); hintResizeConn = nil end
	if hintGui then hintGui:Destroy(); hintGui = nil end
	clearCb3DHint()
end

local function squareToCellCoords(sq: number, flipped: boolean): (number, number)
	local f = (sq - 1) % 8
	local r = (sq - 1) // 8
	return flipped and (7 - f) or f, flipped and r or (7 - r)
end

local function drawArrowSegment(parent: Instance, p1: Vector2, p2: Vector2, thickness: number, color: Color3, transparency: number, zIndex: number)
	local diff = p2 - p1
	local len = diff.Magnitude
	if len < 1 then return end
	local mid = (p1 + p2) / 2
	local line = Instance.new("Frame")
	line.Name = "ArrowSeg"
	line.BorderSizePixel = 0
	line.BackgroundColor3 = color
	line.BackgroundTransparency = transparency
	line.AnchorPoint = Vector2.new(0.5, 0.5)
	line.Position = UDim2.fromOffset(mid.X, mid.Y)
	line.Size = UDim2.fromOffset(len + thickness * 0.4, thickness)
	line.Rotation = math.deg(math.atan2(diff.Y, diff.X))
	line.ZIndex = zIndex
	line.Parent = parent
	Instance.new("UICorner", line).CornerRadius = UDim.new(1, 0)
end

local function drawPixelArrow(parent: Instance, boardSize: Vector2, fromSq: number, toSq: number, flipped: boolean, color: Color3, transparency: number, scaleFactor: number, zIndex: number)
	local cellW, cellH = boardSize.X / 8, boardSize.Y / 8
	local cellMin = math.min(cellW, cellH)
	local fx1, fy1 = squareToCellCoords(fromSq, flipped)
	local fx2, fy2 = squareToCellCoords(toSq, flipped)
	local pFrom = Vector2.new((fx1 + 0.5) * cellW, (fy1 + 0.5) * cellH)
	local pTo = Vector2.new((fx2 + 0.5) * cellW, (fy2 + 0.5) * cellH)
	if (pTo - pFrom).Magnitude < 1 then return end

	local df = math.abs((fromSq - 1) % 8 - (toSq - 1) % 8)
	local dr = math.abs((fromSq - 1) // 8 - (toSq - 1) // 8)
	local isKnight = (df == 1 and dr == 2) or (df == 2 and dr == 1)

	local thickness = math.max(4, math.round(cellMin * 0.11 * scaleFactor))
	local tipBack = cellMin * 0.18
	local startOffset = cellMin * 0.16
	local headLen = cellMin * 0.34 * scaleFactor
	local lastDir: Vector2
	local tipPoint: Vector2

	if isKnight then
		local delta = pTo - pFrom
		local elbow = math.abs(delta.X) > math.abs(delta.Y) and Vector2.new(pTo.X, pFrom.Y) or Vector2.new(pFrom.X, pTo.Y)
		local dir1 = (elbow - pFrom).Unit
		local dir2 = (pTo - elbow).Unit
		lastDir = dir2
		tipPoint = pTo - dir2 * tipBack
		drawArrowSegment(parent, pFrom + dir1 * startOffset, elbow, thickness, color, transparency, zIndex)
		drawArrowSegment(parent, elbow, tipPoint, thickness, color, transparency, zIndex)
	else
		local dir = (pTo - pFrom).Unit
		lastDir = dir
		tipPoint = pTo - dir * tipBack
		drawArrowSegment(parent, pFrom + dir * startOffset, tipPoint, thickness, color, transparency, zIndex)
	end

	local wingAngle = math.rad(38)
	for _, sign in ipairs({ 1, -1 }) do
		local a = wingAngle * sign
		local cosA, sinA = math.cos(a), math.sin(a)
		local rot = Vector2.new(lastDir.X * cosA - lastDir.Y * sinA, lastDir.X * sinA + lastDir.Y * cosA)
		drawArrowSegment(parent, tipPoint, tipPoint - rot * headLen, thickness, color, transparency, zIndex + 1)
	end
end

local function createSquareHighlight(parent: Instance, sq: number, flipped: boolean, fillColor: Color3, fillTrans: number, strokeColor: Color3, badgeText: string, zIndex: number)
	local fx, fy = squareToCellCoords(sq, flipped)
	local box = Instance.new("Frame")
	box.Name = "HintSquare_" .. tostring(sq)
	box.BackgroundColor3 = fillColor
	box.BackgroundTransparency = fillTrans
	box.BorderSizePixel = 0
	box.Position = UDim2.fromScale(fx / 8, fy / 8)
	box.Size = UDim2.fromScale(0.125, 0.125)
	box.ZIndex = zIndex
	box.Parent = parent
	Instance.new("UICorner", box).CornerRadius = UDim.new(0.12, 0)

	local stroke = Instance.new("UIStroke")
	stroke.Color = strokeColor
	stroke.Thickness = 2.5
	stroke.Transparency = 0.15
	stroke.Parent = box

	local lbl = Instance.new("TextLabel")
	lbl.BackgroundColor3 = strokeColor
	lbl.BackgroundTransparency = 0.18
	lbl.BorderSizePixel = 0
	lbl.AnchorPoint = Vector2.new(1, 0)
	lbl.Position = UDim2.fromScale(0.96, 0.04)
	lbl.Size = UDim2.fromScale(0.52, 0.20)
	lbl.Font = Enum.Font.GothamBold
	lbl.Text = badgeText
	lbl.TextColor3 = Color3.fromRGB(15, 20, 28)
	lbl.TextScaled = true
	lbl.ZIndex = zIndex + 2
	lbl.Parent = box
	Instance.new("UICorner", lbl).CornerRadius = UDim.new(0.3, 0)
end

local function drawCb3DHint(result: any, curSnap: StateSnapshot): boolean
	local function resolveSqPart(sq64: number): BasePart?
		if IS_CHESS_COOKIE then
			local b = workspace:FindFirstChild("Board")
			if not b then return nil end
			local x, y = ckFromSq64(sq64)
			local node = b:FindFirstChild(tostring(x) .. "," .. tostring(y))
			if node then
				if node:IsA("BasePart") then return node end
				if node:IsA("Model") then return node.PrimaryPart or node:FindFirstChildWhichIsA("BasePart") end
			end
			return nil
		end
		local tbl = curSnap.bv and curSnap.bv.tableRef
		local squares = tbl and tbl.squares
		if typeof(squares) ~= "Instance" then return nil end
		local p = squares:FindFirstChild(tostring(sq64))
		return (p and p:IsA("BasePart")) and p or nil
	end

	local mv: NormMove = result.move
	local fromPart = resolveSqPart(mv.from64)
	local toPart = resolveSqPart(mv.to64)
	if not fromPart or not toPart then
		clearCb3DHint()
		return false
	end

	local hintKey = tostring(mv.from64) .. "->" .. tostring(mv.to64)
	if Cb3DHintFolder and Cb3DHintFolder.Parent and last3DKey == hintKey then return true end
	clearCb3DHint()
	last3DKey = hintKey

	local folder = Instance.new("Folder")
	folder.Name = "ChessLines3D"
	folder.Parent = workspace.CurrentCamera or workspace
	Cb3DHintFolder = folder

	local function makeBar(a: Vector3, b: Vector3, color: Color3, width: number)
		local diff = b - a
		local len = diff.Magnitude
		if len < 0.04 then return end
		local bar = Instance.new("Part")
		bar.Anchored = true
		bar.CanCollide = false
		bar.CanQuery = false
		bar.CanTouch = false
		bar.CastShadow = false
		bar.Material = Enum.Material.Neon
		bar.Color = color
		bar.Transparency = 0.15
		bar.Size = Vector3.new(width, 0.016, len)
		bar.CFrame = CFrame.lookAt((a + b) * 0.5, b)
		bar.Parent = folder
	end

	local yLift = math.max(fromPart.Size.Y, toPart.Size.Y) * 0.5 + 0.03
	local pA = fromPart.Position + Vector3.new(0, yLift, 0)
	local pB = toPart.Position + Vector3.new(0, yLift, 0)
	local width = math.max(0.05, math.min(fromPart.Size.X, fromPart.Size.Z) * 0.14)
	makeBar(pA, pB, CFG.HintColor, width)
	return true
end

local function findBoardFrame(): GuiObject?
	if IS_CHESS_COOKIE then return nil end
	if IS_CHESSBLOX then
		local b2d = playerGui:FindFirstChild("Board2D")
		if b2d and b2d:IsA("ScreenGui") and b2d.Enabled then
			local b = b2d:FindFirstChild("Board")
			if b and b:IsA("GuiObject") and b.Visible then
				return (b:FindFirstChild("Squares") :: GuiObject?) or b
			end
		end
		return nil
	end
	if BoardViewInstance and typeof(BoardViewInstance.frame) == "Instance" and BoardViewInstance.frame.Parent then
		return BoardViewInstance.frame
	end
	for _, desc in ipairs(playerGui:GetDescendants()) do
		if desc.Name == "Board" and desc:IsA("GuiObject") and desc.Visible then return desc end
	end
	return nil
end

local function drawHint(result: any, snap: StateSnapshot?): boolean
	if not result or not result.move or not isMyTurn() then return false end
	if hintResizeConn then hintResizeConn:Disconnect(); hintResizeConn = nil end
	if hintGui then hintGui:Destroy(); hintGui = nil end

	local curSnap = snap or getStateSnapshot()
	if not curSnap then return false end
	currentHintResult = result

	local drew3D = false
	if IS_CHESSBLOX or IS_CHESS_COOKIE then
		drew3D = drawCb3DHint(result, curSnap)
	else
		clearCb3DHint()
	end

	local frame = findBoardFrame()
	if not frame or not isGuiActuallyVisible(frame) then return drew3D end

	local flipped = (curSnap.bv and curSnap.bv.flipped == true) or (curSnap.turn == -1)
	local absSize = frame.AbsoluteSize
	if absSize.X < 40 or absSize.Y < 40 then absSize = Vector2.new(480, 480) end

	local container = Instance.new("Frame")
	container.Name = "ChessLinesOverlay"
	container.BackgroundTransparency = 1
	if IS_CHESSBLOX and frame.Name == "Squares" and frame.Parent and frame.Parent:IsA("GuiObject") then
		container.AnchorPoint = frame.AnchorPoint
		container.Position = frame.Position
		container.Size = frame.Size
		container.ZIndex = 60
		container.Parent = frame.Parent
	else
		container.Size = UDim2.fromScale(1, 1)
		container.ZIndex = 45
		container.Parent = frame
	end
	hintGui = container

	local mv: NormMove = result.move
	local pieceId = math.abs(curSnap.board64[mv.from64] or 0)
	local fromBadge = (PIECE_CODES[pieceId] or "?") .. " " .. sq64ToAlg(mv.from64)
	local promoTag = (mv.promo ~= 0) and ("=" .. (ID_TO_PROMO[mv.promo] or "Q")) or ""
	local toBadge = ((curSnap.board64[mv.to64] or 0) ~= 0 and "x " or "> ") .. sq64ToAlg(mv.to64) .. promoTag

	createSquareHighlight(container, mv.from64, flipped, CFG.FromColor, 0.72, CFG.FromColor, fromBadge, 46)
	createSquareHighlight(container, mv.to64, flipped, CFG.ToColor, 0.66, CFG.ToColor, toBadge, 46)
	drawPixelArrow(container, absSize, mv.from64, mv.to64, flipped, CFG.HintColor, 0.16, 1.0, 49)

	hintResizeConn = frame:GetPropertyChangedSignal("AbsoluteSize"):Connect(function()
		if alive and CFG.HintEnabled and currentHintResult == result and isMyTurn() then
			task.defer(drawHint, result, nil)
		end
	end)
	return true
end

-- ============================================================================
-- 4. GUI ARRASTRABLE + BOTÓN MINIMIZAR / ABRIR
-- ============================================================================
local gui = Instance.new("ScreenGui")
gui.Name = "ChessLinesAssistantGui"
gui.ResetOnSpawn = false
gui.ZIndexBehavior = Enum.ZIndexBehavior.Sibling
gui.Parent = playerGui

local panel = Instance.new("Frame")
panel.Name = "Panel"
panel.Size = UDim2.fromOffset(215, 118)
panel.Position = UDim2.fromOffset(24, 140)
panel.BackgroundColor3 = Color3.fromRGB(17, 24, 39)
panel.BorderSizePixel = 0
panel.Active = true
panel.Parent = gui
Instance.new("UICorner", panel).CornerRadius = UDim.new(0, 8)

local topBar = Instance.new("Frame")
topBar.Name = "TopBar"
topBar.Size = UDim2.new(1, 0, 0, 28)
topBar.BackgroundColor3 = Color3.fromRGB(37, 99, 235)
topBar.BorderSizePixel = 0
topBar.Active = true
topBar.Parent = panel
Instance.new("UICorner", topBar).CornerRadius = UDim.new(0, 8)

local titleLbl = Instance.new("TextLabel")
titleLbl.Size = UDim2.new(1, -36, 1, 0)
titleLbl.Position = UDim2.fromOffset(10, 0)
titleLbl.BackgroundTransparency = 1
titleLbl.Text = "Ajedrez Líneas"
titleLbl.TextColor3 = Color3.new(1, 1, 1)
titleLbl.TextXAlignment = Enum.TextXAlignment.Left
titleLbl.Font = Enum.Font.GothamBold
titleLbl.TextSize = 12
titleLbl.Parent = topBar

local minBtn = Instance.new("TextButton")
minBtn.Name = "MinBtn"
minBtn.Size = UDim2.fromOffset(22, 20)
minBtn.Position = UDim2.new(1, -26, 0.5, -10)
minBtn.BackgroundColor3 = Color3.fromRGB(29, 78, 216)
minBtn.Text = "—"
minBtn.TextColor3 = Color3.new(1, 1, 1)
minBtn.Font = Enum.Font.GothamBold
minBtn.TextSize = 13
minBtn.Parent = topBar

local body = Instance.new("Frame")
body.Name = "Body"
body.Size = UDim2.new(1, 0, 1, -28)
body.Position = UDim2.fromOffset(0, 28)
body.BackgroundTransparency = 1
body.Parent = panel

local traceBtn = Instance.new("TextButton")
traceBtn.Size = UDim2.new(1, -16, 0, 30)
traceBtn.Position = UDim2.fromOffset(8, 8)
traceBtn.BackgroundColor3 = Color3.fromRGB(16, 185, 129)
traceBtn.Text = "Trazar Línea"
traceBtn.TextColor3 = Color3.fromRGB(6, 40, 28)
traceBtn.Font = Enum.Font.GothamBold
traceBtn.TextSize = 12
traceBtn.Parent = body

local clearBtn = Instance.new("TextButton")
clearBtn.Size = UDim2.new(1, -16, 0, 24)
clearBtn.Position = UDim2.fromOffset(8, 42)
clearBtn.BackgroundColor3 = Color3.fromRGB(51, 65, 85)
clearBtn.Text = "Borrar Líneas"
clearBtn.TextColor3 = Color3.new(1, 1, 1)
clearBtn.Font = Enum.Font.GothamMedium
clearBtn.TextSize = 11
clearBtn.Parent = body

local statusLbl = Instance.new("TextLabel")
statusLbl.Size = UDim2.new(1, -16, 0, 18)
statusLbl.Position = UDim2.fromOffset(8, 68)
statusLbl.BackgroundTransparency = 1
statusLbl.Text = "Listo"
statusLbl.TextColor3 = Color3.fromRGB(148, 163, 184)
statusLbl.Font = Enum.Font.Gotham
statusLbl.TextSize = 11
statusLbl.TextXAlignment = Enum.TextXAlignment.Left
statusLbl.Parent = body

-- Minimizar / Abrir
local minimized = false
minBtn.MouseButton1Click:Connect(function()
	minimized = not minimized
	body.Visible = not minimized
	panel.Size = minimized and UDim2.fromOffset(215, 28) or UDim2.fromOffset(215, 118)
	minBtn.Text = minimized and "+" or "—"
end)

-- Arrastrar ventana (mouse y táctil)
local dragging = false
local dragStart = Vector2.zero
local startPos = UDim2.new()

topBar.InputBegan:Connect(function(input)
	if input.UserInputType == Enum.UserInputType.MouseButton1 or input.UserInputType == Enum.UserInputType.Touch then
		dragging = true
		dragStart = Vector2.new(input.Position.X, input.Position.Y)
		startPos = panel.Position
	end
end)

UserInputService.InputChanged:Connect(function(input)
	if dragging and (input.UserInputType == Enum.UserInputType.MouseMovement or input.UserInputType == Enum.UserInputType.Touch) then
		local delta = Vector2.new(input.Position.X, input.Position.Y) - dragStart
		panel.Position = UDim2.new(
			startPos.X.Scale,
			startPos.X.Offset + delta.X,
			startPos.Y.Scale,
			startPos.Y.Offset + delta.Y
		)
	end
end)

UserInputService.InputEnded:Connect(function(input)
	if input.UserInputType == Enum.UserInputType.MouseButton1 or input.UserInputType == Enum.UserInputType.Touch then
		dragging = false
	end
end)

traceBtn.MouseButton1Click:Connect(function()
	if not isMyTurn() then
		clearHint()
		statusLbl.Text = "No es tu turno"
		return
	end
	local snap = getStateSnapshot()
	if not snap or #snap.legalMoves == 0 then
		statusLbl.Text = "Sin tablero o jugadas"
		return
	end
	statusLbl.Text = "Calculando..."
	task.spawn(function()
		local res = solveFastMove(snap)
		if not alive then return end
		if res and res.move then
			drawHint(res, snap)
			statusLbl.Text = string.format("%s -> %s (%s)", sq64ToAlg(res.move.from64), sq64ToAlg(res.move.to64), tostring(res.evalText))
		else
			statusLbl.Text = "Sin jugada"
		end
	end)
end)

clearBtn.MouseButton1Click:Connect(function()
	clearHint()
	statusLbl.Text = "Líneas borradas"
end)
