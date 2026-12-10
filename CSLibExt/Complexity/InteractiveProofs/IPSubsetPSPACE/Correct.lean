/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.InteractiveProofs.IPSubsetPSPACE.Program
public import CSLibExt.Complexity.InteractiveProofs.IPSubsetPSPACE.Interp

/-!
# Correctness of the IP program: the consistency check

The effect of the steps of the register program `ipProg` under the bounded semantics, starting
with the consistency check of a coin string against a transcript.
-/

@[expose] public section

namespace Cslib.Complexity.InteractiveProofs.IPSubsetPSPACE

open Function MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory

theorem bitEncode_listBool (l : List Bool) : bitEncode l = encL l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    change ((((b :: l).map bitEncode).map delimit).flatten) = _
    change [true, b, false] ++ (((l.map bitEncode).map delimit).flatten) = _
    rw [show (((l.map bitEncode).map delimit).flatten) = bitEncode l from rfl, ih]
    rfl

/-- **Encoding of a verifier input.** `wr x w p` is the reverse of the bitstring encoding of
$(x, w, p)$, the form in which the program keeps it. -/
def wr (x w : List Bool) (p : List (List Bool)) : List Bool :=
  (bitEncode ((x, w, p) : List Bool × List Bool × List (List Bool))).reverse

theorem wr_append (x w : List Bool) (p : List (List Bool)) (e : List Bool) :
    wr x w (p ++ [e]) = (delimit (encL e)).reverse ++ wr x w p := by
  have h : bitEncode (p ++ [e]) = bitEncode p ++ delimit (encL e) := by
    change (((p ++ [e]).map bitEncode).map delimit).flatten =
      ((p.map bitEncode).map delimit).flatten ++ _
    simp [bitEncode_listBool]
  simp only [wr]
  change (delimit (bitEncode x) ++ (delimit (bitEncode w) ++ bitEncode (p ++ [e]))).reverse = _
  change _ = _ ++ (delimit (bitEncode x) ++ (delimit (bitEncode w) ++ bitEncode p)).reverse
  rw [h]
  simp

theorem wr_nil (x w : List Bool) :
    wr x w [] = (delimit (encL w)).reverse ++ (delimit (encL x)).reverse := by
  simp only [wr]
  change (delimit (bitEncode x) ++ (delimit (bitEncode w) ++ [])).reverse = _
  simp [bitEncode_listBool]

@[simp] theorem length_encL (l : List Bool) : (encL l).length = 3 * l.length := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [encL] at ih ⊢; omega

theorem wr_append2 (x w : List Bool) (p : List (List Bool)) (m a : List Bool) :
    wr x w (p ++ [m, a]) = (delimit (encL a)).reverse ++ ((delimit (encL m)).reverse ++
      wr x w p) := by
  rw [show p ++ [m, a] = (p ++ [m]) ++ [a] by simp, wr_append, wr_append]

theorem reverse_wr (x w : List Bool) (p : List (List Bool)) :
    (wr x w p).reverse = bitEncode ((x, w, p) : List Bool × List Bool × List (List Bool)) := by
  simp [wr]

set_option hygiene false in
/-- Bounds every register of an explicit state from the bound `hs` on the initial state and the
length facts in the context. -/
scoped macro "bdt" : tactic => `(tactic| (intro r; have hr := hs r; cases r <;>
  simp [Function.update_apply, run1, neR, length_encL, pc, *] at hr ⊢ <;> omega))

variable {Vmsg : List Bool × List Bool × List (List Bool) → List Bool}
  {Vdec : List Bool × List Bool × List (List Bool) → Bool} {Ω : Oracle Bool}
  (hmsg : ∀ a, Ω.Ret true (bitEncode a) (bitEncode (Vmsg a)))
  (hdec : ∀ a, Ω.Ret false (bitEncode a) (bitEncode (Vdec a)))
  {B : ℕ}

include hmsg in
theorem exec_consA {n L : ℕ} {u : Regs Reg} {x w : List Bool} {p : List (List Bool)}
    {m rest : List Bool}
    (hT2 : u .T2 = delimit m ++ rest) (hWR : u .WR = wr x w p)
    (hMC : u .MC = []) (hWR2 : u .WR2 = []) (hW : u .W = []) (hO : u .O = []) (hMO : u .MO = [])
    (hE : u .E = []) (hEQ : u .EQ = []) (hY1 : u .Y1 = [])
    (hn : n + 20 ≤ B) (hL : L + 10 ≤ B) (h1L : 1 ≤ L) (hs : Bd L u)
    (hVL : (encL (Vmsg (x, w, p))).length ≤ L) :
    Exec body Ω.Ret B n consA u
      (update (update (update u .T2 rest) .MC m) .EQ [decide (Vmsg (x, w, p) = m)]) := by
  have fT2 := hs .T2
  rw [hT2] at fT2
  simp only [List.length_append, length_delimit] at fT2
  rw [length_encL] at hVL
  have hWp := hs .WR
  rw [hWR] at hWp
  have hret := hmsg (x, w, p)
  rw [← reverse_wr, bitEncode_listBool] at hret
  refine Exec.seq (exec_popBlk (B := B) (L := L) (l := m) (rest := rest)
    (by decide) (by decide) (by decide) hT2 hY1 (by omega) (by omega) hs (by bdt)) ?_
  refine Exec.seq (exec_cp (B := B) (by decide) (by decide) (by decide) (by simp [hY1])
    (by omega) (Bd.mono (by bdt) (by omega)) (Bd.mono (by bdt) (by omega))) ?_
  refine Exec.seq (exec_mv (B := B) (by decide) (by omega) (Bd.mono (by bdt) (by omega))
    (Bd.mono (by bdt) (by omega))) ?_
  refine Exec.seq (Exec.call (by simpa [Function.update_apply, hWR, hWR2, hW] using hret)
    ⟨by omega, Bd.mono (by bdt) (by omega)⟩) ?_
  refine Exec.seq (exec_clr (B := B) _ (by omega) (Bd.mono (by bdt) (by omega))) ?_
  refine Exec.seq (exec_dec3 (B := B) (L := L) (v := Vmsg (x, w, p)) (by decide)
    (by simp [hO, bitEncode_listBool]) (by omega) (by omega) (by bdt)
    (by simp [Function.update_apply, hMO]; omega)) ?_
  refine Exec.seq (exec_cp (B := B) (by decide) (by decide) (by decide) (by simp [hY1])
    (by omega) (Bd.mono (by bdt) (by omega)) (Bd.mono (by bdt) (by omega))) ?_
  refine (exec_eqR (B := B) (L := L) (by decide) (by decide) (by decide)
    (by simp [Function.update_apply, hEQ]) (by omega) (by omega) h1L (by bdt)).cast ?_
  funext r
  cases r <;> simp [Function.update_apply, *]

theorem exec_consB {n L : ℕ} {u : Regs Reg} {f e : Bool} (hOK : u .OK = [f])
    (hEQ : u .EQ = [e]) (hn : n + 10 ≤ B) (hL : L + 10 ≤ B) (h1L : 1 ≤ L) (hs : Bd L u) :
    Exec body Ω.Ret B n consB u (update (update u .OK [f && e]) .EQ []) := by
  cases e
  all_goals
    refine Exec.seq (exec_run1 (B := B) (.ifh Reg.EQ .skip (neR Reg.OK) .skip)
      (by simp [LoopFree, neR]) (by simp [dep, neR]; omega) (by bdt)) ?_
    refine (exec_clr (B := B) _ (by omega) (Bd.mono (by bdt) (by omega))).cast ?_
    funext r
    cases r <;> simp [Function.update_apply, run1, neR, *]

theorem exec_consC {n L : ℕ} {u : Regs Reg} {x w : List Bool} {p : List (List Bool)}
    {m a rest : List Bool}
    (hT2 : u .T2 = delimit a ++ rest) (hWR : u .WR = wr x w p) (hMC : u .MC = m)
    (hY1 : u .Y1 = []) (hn : n + 20 ≤ B) (hL : L + 10 ≤ B) (h1L : 1 ≤ L) (hs : Bd L u)
    (hT : (delimit a ++ delimit m ++ u .T).length ≤ L)
    (hWRL : (wr x w (p ++ [m, a])).length ≤ L) :
    Exec body Ω.Ret B n consC u
      (update (update (update (update u .T2 rest) .T (delimit a ++ delimit m ++ u .T)) .WR
        (wr x w (p ++ [m, a]))) .MC []) := by
  have fT2 := hs .T2
  rw [hT2] at fT2
  simp only [List.length_append, length_delimit] at fT2
  rw [wr_append2] at hWRL
  simp only [List.length_append, List.length_reverse, length_delimit, length_encL] at hWRL hT
  have hWp := hs .WR
  rw [hWR] at hWp
  have hm := hs .MC
  rw [hMC] at hm
  refine Exec.seq (exec_pushEnc (B := B) (by decide) (by decide) (by decide)
    (by simp [Function.update_apply, *]) (by omega) (Bd.mono (by bdt) (by omega))
    (Bd.mono (by bdt) (by omega))) ?_
  refine Exec.seq (exec_pushBlk (B := B) (by decide) (by decide) (by decide)
    (by simp [Function.update_apply, *]) (by omega) (Bd.mono (by bdt) (by omega))
    (Bd.mono (by bdt) (by omega))) ?_
  refine Exec.seq (exec_popBlk (B := B) (L := L) (l := a) (rest := rest)
    (by decide) (by decide) (by decide) (by simp [Function.update_apply, *])
    (by simp [Function.update_apply, *]) (by omega) (by omega) (by bdt) (by bdt)) ?_
  refine Exec.seq (exec_pushEnc (B := B) (by decide) (by decide) (by decide)
    (by simp [Function.update_apply, *]) (by omega) (Bd.mono (by bdt) (by omega))
    (Bd.mono (by bdt) (by omega))) ?_
  refine (exec_pushBlk (B := B) (by decide) (by decide) (by decide)
    (by simp [Function.update_apply, *]) (by omega) (Bd.mono (by bdt) (by omega))
    (Bd.mono (by bdt) (by omega))).cast ?_
  funext r
  cases r <;> simp [Function.update_apply, wr_append2, *]

@[simp] theorem tr_nil : tr [] = [] := rfl

theorem Exec.cast_start {body : Pr → Cm} {Ret : Bool → List Bool → List Bool → Prop} {n : ℕ}
    {c : Cm} {s s' t : Regs Reg} (h : Exec body Ret B n c s' t) (e : s = s') :
    Exec body Ret B n c s t := e ▸ h

include hmsg in
theorem exec_consBody {n L : ℕ} {u : Regs Reg} {x w : List Bool} {p : List (List Bool)}
    {m a rest : List Bool} {f : Bool}
    (hT2 : u .T2 = delimit m ++ delimit a ++ rest) (hWR : u .WR = wr x w p) (hOK : u .OK = [f])
    (hMC : u .MC = []) (hWR2 : u .WR2 = []) (hW : u .W = []) (hO : u .O = []) (hMO : u .MO = [])
    (hE : u .E = []) (hEQ : u .EQ = []) (hY1 : u .Y1 = [])
    (hn : n + 30 ≤ B) (hL : L + 20 ≤ B) (h1L : 1 ≤ L) (hs : Bd L u)
    (hT : (delimit a ++ delimit m ++ u .T).length ≤ L)
    (hWRL : (wr x w (p ++ [m, a])).length ≤ L)
    (hVL : (encL (Vmsg (x, w, p))).length ≤ L) :
    Exec body Ω.Ret B n consBody u
      (update (update (update (update u .T2 rest) .T (delimit a ++ delimit m ++ u .T)) .WR
        (wr x w (p ++ [m, a]))) .OK [f && decide (Vmsg (x, w, p) = m)]) := by
  have hA := exec_consA hmsg (B := B) (n := n + 1) (L := L) (rest := delimit a ++ rest)
    (by rw [hT2, List.append_assoc]) hWR hMC hWR2 hW hO hMO hE hEQ hY1 (by omega) (by omega)
    h1L hs hVL
  have fT2 := hs .T2
  rw [hT2] at fT2
  simp only [List.length_append, length_delimit] at fT2
  have hbA : Bd L (update (update (update u .T2 (delimit a ++ rest)) .MC m) .EQ
      [decide (Vmsg (x, w, p) = m)]) := by bdt
  have hB := exec_consB (Ω := Ω) (B := B) (n := n + 1) (L := L) (f := f)
    (e := decide (Vmsg (x, w, p) = m)) (by simp [Function.update_apply, hOK])
    (by simp [Function.update_apply]) (by omega) (by omega) h1L hbA
  have hbB : Bd L (update (update (update (update (update u .T2 (delimit a ++ rest)) .MC m) .EQ
      [decide (Vmsg (x, w, p) = m)]) .OK [f && decide (Vmsg (x, w, p) = m)]) .EQ []) := by
    intro r; have hr := hbA r; cases r <;> simp [Function.update_apply] at hr ⊢ <;> omega
  have hC := exec_consC (Ω := Ω) (B := B) (n := n) (L := L) (p := p) (m := m) (a := a)
    (rest := rest) (by simp [Function.update_apply]) (by simp [Function.update_apply, hWR])
    (by simp [Function.update_apply]) (by simp [Function.update_apply, hY1]) (by omega)
    (by omega) h1L hbB (by simpa [Function.update_apply] using hT) hWRL
  refine Exec.seq hA (Exec.seq hB (hC.cast ?_))
  funext r
  cases r <;> simp [Function.update_apply, *]

/-- **Stack form of a transcript.** `rep ps` holds the self-delimiting blocks of the entries of
`tr ps`, the last entry on top. -/
def rep (ps : List (List Bool × List Bool)) : List Bool :=
  ((tr ps).reverse.map delimit).flatten

theorem rep_append (ps : List (List Bool × List Bool)) (m a : List Bool) :
    rep (ps ++ [(m, a)]) = delimit a ++ delimit m ++ rep ps := by
  simp [rep, tr_append]

theorem length_wr_append (x w : List Bool) (p : List (List Bool)) :
    ∀ q : List (List Bool), (wr x w (p ++ q)).length =
      (wr x w p).length + (q.map fun e => (delimit (encL e)).length).sum
  | [] => by simp
  | e :: q => by
    rw [show p ++ e :: q = (p ++ [e]) ++ q by simp, length_wr_append x w (p ++ [e]) q,
      wr_append]
    simp; omega

theorem length_rep_append (ps qs : List (List Bool × List Bool)) :
    (rep (ps ++ qs)).length = (rep ps).length + (rep qs).length := by
  simp [rep, tr, List.length_flatten, List.sum_append, Nat.add_comm]

include hmsg in
theorem exec_consLoop {n L : ℕ} (x w : List Bool) (ps : List (List Bool × List Bool))
    (hn : n + 31 ≤ B) (hL : L + 20 ≤ B) (h1L : 1 ≤ L)
    (hV : ∀ p, (wr x w p).length ≤ (wr x w (tr ps)).length →
      (encL (Vmsg (x, w, p))).length ≤ L)
    (hWRL : (wr x w (tr ps)).length ≤ L) (hRep : (rep ps).length ≤ L) :
    ∀ (qs pre : List (List Bool × List Bool)) (u : Regs Reg) (f : Bool), pre ++ qs = ps →
      u .T2 = ((tr qs).map delimit).flatten → u .T = rep pre → u .WR = wr x w (tr pre) →
      u .OK = [f] → u .MC = [] → u .WR2 = [] → u .W = [] → u .O = [] → u .MO = [] →
      u .E = [] → u .EQ = [] → u .Y1 = [] → Bd L u →
      Exec body Ω.Ret B n (.whl .T2 true true consBody) u
        (update (update (update (update u .T2 []) .T (rep ps)) .WR (wr x w (tr ps))) .OK
          [f && consP Vmsg x w (tr pre) qs])
  | [], pre, u, f, hps, hT2, hT, hWR, hOK, _, _, _, _, _, _, _, _, hs => by
    simp only [List.append_nil] at hps
    subst hps
    refine (Exec.whlF (by rw [hT2]; rfl) ⟨by omega, hs.mono (by omega)⟩).cast ?_
    funext r
    cases r <;> simp [consP, tr, *]
  | (m, a) :: rest, pre, u, f, hps, hT2, hT, hWR, hOK, hMC, hWR2, hW, hO, hMO, hE, hEQ, hY1,
      hs => by
    have hps' : (pre ++ [(m, a)]) ++ rest = ps := by simpa using hps
    have hle : (wr x w (tr pre ++ [m, a])).length ≤ (wr x w (tr ps)).length := by
      rw [← hps', show tr (pre ++ [(m, a)] ++ rest) = (tr pre ++ [m, a]) ++ tr rest
        by simp [tr]]
      rw [length_wr_append x w (tr pre ++ [m, a])]; omega
    have hle0 : (wr x w (tr pre)).length ≤ (wr x w (tr ps)).length := by
      refine le_trans ?_ hle
      rw [length_wr_append x w (tr pre) [m, a]]; omega
    have hRep' : (rep (pre ++ [(m, a)])).length ≤ L := by
      refine le_trans ?_ hRep
      rw [← hps', length_rep_append (pre ++ [(m, a)]) rest]; omega
    have hb := exec_consBody hmsg (B := B) (n := n + 1) (L := L) (p := tr pre) (m := m) (a := a)
      (rest := ((tr rest).map delimit).flatten) (f := f)
      (by rw [hT2]; simp [tr]) hWR hOK hMC hWR2 hW hO hMO hE hEQ hY1 (by omega) hL h1L hs
      (by rw [hT, ← rep_append]; exact hRep') (le_trans hle hWRL) (hV _ hle0)
    have ih := exec_consLoop x w ps hn hL h1L hV hWRL hRep rest (pre ++ [(m, a)])
      (update (update (update (update u .T2 ((tr rest).map delimit).flatten) .T
        (delimit a ++ delimit m ++ u .T)) .WR (wr x w (tr pre ++ [m, a]))) .OK
        [f && decide (Vmsg (x, w, tr pre) = m)])
      (f && decide (Vmsg (x, w, tr pre) = m)) hps' (by simp [Function.update_apply])
      (by simp [Function.update_apply, hT, rep_append])
      (by simp [Function.update_apply, tr_append])
      (by simp [Function.update_apply]) (by simp [Function.update_apply, hMC])
      (by simp [Function.update_apply, hWR2]) (by simp [Function.update_apply, hW])
      (by simp [Function.update_apply, hO]) (by simp [Function.update_apply, hMO])
      (by simp [Function.update_apply, hE]) (by simp [Function.update_apply, hEQ])
      (by simp [Function.update_apply, hY1])
      (by
        intro r; have hr := hs r
        have h1 := le_trans hle hWRL
        have h2 := hRep'
        rw [rep_append] at h2
        cases r <;> simp [Function.update_apply, tr_append, hT, hT2, tr] at hr h1 h2 ⊢ <;> omega)
    refine .whlT (by rw [hT2]; simp [tr]; cases m <;> rfl) hb (ih.cast ?_)
    funext r
    cases r <;> simp [Function.update_apply, consP, tr_append, Bool.and_assoc]

theorem exec_visA {n L : ℕ} {u : Regs Reg} {x w : List Bool} {ps : List (List Bool × List Bool)}
    (hX : u .X = x.reverse) (hC : u .C = w) (hT : u .T = rep ps) (hOK : u .OK = [])
    (hE : u .E = []) (hWR : u .WR = []) (hT2 : u .T2 = []) (hY1 : u .Y1 = [])
    (hn : n + 20 ≤ B) (hL : L + 10 ≤ B) (h1L : 1 ≤ L) (hs : Bd L u)
    (hWRL : (wr x w []).length ≤ L) :
    Exec body Ω.Ret B n visA u
      (update (update (update (update u .OK [true]) .WR (wr x w [])) .T []) .T2
        ((tr ps).map delimit).flatten) := by
  rw [wr_nil] at hWRL
  simp only [List.length_append, List.length_reverse, length_delimit, length_encL] at hWRL
  have hx := hs .X
  rw [hX, List.length_reverse] at hx
  have hrep := hs .T
  rw [hT] at hrep
  refine Exec.seq (exec_push (B := B) _ _ (by omega) (Bd.mono (by bdt) (by omega))) ?_
  refine Exec.seq (exec_mv (B := B) (by decide) (by omega) (Bd.mono (by bdt) (by omega))
    (Bd.mono (by bdt) (by omega))) ?_
  refine Exec.seq (exec_pushEnc (B := B) (by decide) (by decide) (by decide)
    (by simp [Function.update_apply, *]) (by omega) (Bd.mono (by bdt) (by omega))
    (Bd.mono (by bdt) (by omega))) ?_
  refine Exec.seq (exec_mv (B := B) (by decide) (by omega) (Bd.mono (by bdt) (by omega))
    (Bd.mono (by bdt) (by omega))) ?_
  refine Exec.seq (exec_pushEnc (B := B) (by decide) (by decide) (by decide)
    (by simp [Function.update_apply, *]) (by omega) (Bd.mono (by bdt) (by omega))
    (Bd.mono (by bdt) (by omega))) ?_
  refine (exec_moveBlocks (B := B) (L := L) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by omega) (by omega) (tr ps).reverse _
    (by simp [Function.update_apply, hT, rep]) (by simp [Function.update_apply, hE])
    (by simp [Function.update_apply, hY1]) (by bdt)
    (by simp [Function.update_apply, hT, hT2]; omega)).cast ?_
  funext r
  cases r <;> simp [Function.update_apply, wr_nil, *]

theorem bitEncode_bool (b : Bool) : bitEncode b = [b] := rfl

include hdec in
theorem exec_visB {n L : ℕ} {u : Regs Reg} {x w : List Bool} {p : List (List Bool)}
    (hWR : u .WR = wr x w p) (hWR2 : u .WR2 = []) (hW : u .W = []) (hO : u .O = [])
    (hY1 : u .Y1 = []) (hn : n + 10 ≤ B) (hL : L + 10 ≤ B) (h1L : 1 ≤ L) (hs : Bd L u) :
    Exec body Ω.Ret B n visB u (update u .O [Vdec (x, w, p)]) := by
  have hWp := hs .WR
  rw [hWR] at hWp
  have hret := hdec (x, w, p)
  rw [← reverse_wr, bitEncode_bool] at hret
  refine Exec.seq (exec_cp (B := B) (by decide) (by decide) (by decide) (by simp [hY1])
    (by omega) (Bd.mono (by bdt) (by omega)) (Bd.mono (by bdt) (by omega))) ?_
  refine Exec.seq (exec_mv (B := B) (by decide) (by omega) (Bd.mono (by bdt) (by omega))
    (Bd.mono (by bdt) (by omega))) ?_
  refine Exec.seq (Exec.call (by simpa [Function.update_apply, hWR, hWR2, hW] using hret)
    ⟨by omega, Bd.mono (by bdt) (by omega)⟩) ?_
  refine (exec_clr (B := B) _ (by omega) (Bd.mono (by bdt) (by omega))).cast ?_
  funext r
  cases r <;> simp [Function.update_apply, *]

theorem exec_visD {n L Wd c : ℕ} {u : Regs Reg} {cs d : Bool} (hOK : u .OK = [cs])
    (hO : u .O = [d]) (hCNT : u .CNT = bin Wd c) (hONE : u .ONE = bin Wd 1) (hCY : u .CY = [])
    (hY1 : u .Y1 = []) (hY2 : u .Y2 = []) (hn : n + 12 ≤ B) (hL : L + 10 ≤ B) (h1L : 1 ≤ L)
    (hs : Bd L u) :
    Exec body Ω.Ret B n visD u
      (update (update (update (update u .CNT (bin Wd (c + if cs && d then 1 else 0))) .O [])
        .OK []) .WR []) := by
  have hc := hs .CNT
  rw [hCNT, length_bin] at hc
  have hadd : addAux false (bin Wd c) (bin Wd 1) = bin Wd (c + 1) := by
    rw [addAux_bin]; rfl
  have h1 : Exec body Ω.Ret B (n + 1)
      (.ifh .OK .skip .skip (.ifh .O .skip .skip (addB .CNT .ONE .CY .Y1 .Y2))) u
      (update u .CNT (bin Wd (c + if cs && d then 1 else 0))) := by
    refine Exec.ifh ?_
    rw [hOK]
    cases cs
    · exact (exec_skip (by omega) (Bd.mono hs (by omega))).cast (by
        funext r; cases r <;> simp [Function.update_apply, hCNT])
    · refine Exec.ifh ?_
      rw [hO]
      cases d
      · exact (exec_skip (by omega) (Bd.mono hs (by omega))).cast (by
          funext r; cases r <;> simp [Function.update_apply, hCNT])
      · refine (exec_addB (B := B) (L := L) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) hCY hY1 hY2
          (by rw [hCNT, hONE, length_bin, length_bin]) (by omega) (by omega) h1L hs).cast ?_
        rw [hCNT, hONE, hadd]
        rfl
  refine Exec.seq h1 ?_
  refine Exec.seq (exec_clr (B := B) _ (by omega) (Bd.mono (by bdt) (by omega))) ?_
  refine Exec.seq (exec_clr (B := B) _ (by omega) (Bd.mono (by bdt) (by omega))) ?_
  exact exec_clr (B := B) _ (by omega) (Bd.mono (by bdt) (by omega))

include hmsg hdec in
theorem exec_visitC {n L Wd c : ℕ} {u : Regs Reg} {x w : List Bool}
    {ps : List (List Bool × List Bool)}
    (hX : u .X = x.reverse) (hC : u .C = w) (hT : u .T = rep ps) (hCNT : u .CNT = bin Wd c)
    (hONE : u .ONE = bin Wd 1) (hOK : u .OK = []) (hE : u .E = []) (hWR : u .WR = [])
    (hWR2 : u .WR2 = []) (hT2 : u .T2 = []) (hMC : u .MC = []) (hW : u .W = [])
    (hO : u .O = []) (hMO : u .MO = []) (hEQ : u .EQ = []) (hY1 : u .Y1 = [])
    (hY2 : u .Y2 = []) (hCY : u .CY = [])
    (hn : n + 40 ≤ B) (hL : L + 20 ≤ B) (h1L : 1 ≤ L) (hs : Bd L u)
    (hV : ∀ p, (wr x w p).length ≤ (wr x w (tr ps)).length →
      (encL (Vmsg (x, w, p))).length ≤ L)
    (hWRL : (wr x w (tr ps)).length ≤ L) :
    Exec body Ω.Ret B n visitC u
      (update u .CNT (bin Wd (c + if consP Vmsg x w [] ps && Vdec (x, w, tr ps) then 1
        else 0))) := by
  have hW0 : (wr x w []).length ≤ L := by
    refine le_trans ?_ hWRL
    rw [show tr ps = [] ++ tr ps from rfl, length_wr_append x w [] (tr ps)]; omega
  have hrep := hs .T
  rw [hT] at hrep
  have hA := exec_visA (Ω := Ω) (B := B) (n := n + 1) (L := L) hX hC hT hOK hE hWR hT2 hY1
    (by omega) (by omega) h1L hs hW0
  have hbA : Bd L (update (update (update (update u .OK [true]) .WR (wr x w [])) .T []) .T2
      ((tr ps).map delimit).flatten) := by
    have : (((tr ps).map delimit).flatten).length = (rep ps).length := by
      simp [rep, List.length_flatten, List.sum_reverse]
    bdt
  refine .seq hA (.seq (exec_consLoop hmsg (B := B) (n := n + 1) (L := L) x w ps (by omega) hL
    h1L hV hWRL hrep ps [] _ true (by simp) (by simp [Function.update_apply])
    (by simp [Function.update_apply, rep, tr]) (by simp [Function.update_apply, tr])
    (by simp [Function.update_apply]) (by simp [Function.update_apply, hMC])
    (by simp [Function.update_apply, hWR2]) (by simp [Function.update_apply, hW])
    (by simp [Function.update_apply, hO]) (by simp [Function.update_apply, hMO])
    (by simp [Function.update_apply, hE]) (by simp [Function.update_apply, hEQ])
    (by simp [Function.update_apply, hY1]) hbA) (.seq (exec_visB hdec (B := B) (n := n + 1)
    (L := L) (x := x) (w := w) (p := tr ps)
    (by simp [Function.update_apply]) (by simp [Function.update_apply, hWR2])
    (by simp [Function.update_apply, hW]) (by simp [Function.update_apply, hO])
    (by simp [Function.update_apply, hY1]) (by omega) (by omega) h1L (by bdt))
    ((exec_visD (Ω := Ω) (B := B) (n := n) (L := L) (Wd := Wd) (c := c)
    (cs := true && consP Vmsg x w [] ps) (d := Vdec (x, w, tr ps))
    (by simp [Function.update_apply]) (by simp [Function.update_apply])
    (by simp [Function.update_apply, hCNT]) (by simp [Function.update_apply, hONE])
    (by simp [Function.update_apply, hCY]) (by simp [Function.update_apply, hY1])
    (by simp [Function.update_apply, hY2]) (by omega) (by omega) h1L (by bdt)).cast ?_)))
  funext r
  cases r <;> simp [Function.update_apply, *]

/-- **Scratch registers of a coin-string visit.** -/
def scratchC : Reg → Bool
  | .OK | .E | .WR | .WR2 | .T2 | .MC | .W | .O | .MO | .EQ | .Y1 | .Y2 | .CY => true
  | _ => false

include hmsg hdec in
theorem exec_ENC {L Wd : ℕ} {x : List Bool} {ps : List (List Bool × List Bool)}
    (hL : L + 20 ≤ B) (h1L : 1 ≤ L) :
    ∀ (d n c : ℕ) (u : Regs Reg) (σ : List Bool), u .DC = List.replicate d true → u .C = σ →
      u .CNT = bin Wd c → u .X = x.reverse → u .T = rep ps → u .ONE = bin Wd 1 →
      (∀ r, scratchC r = true → u r = []) → n + 4 * d + 45 ≤ B → Bd L u →
      σ.length + d ≤ L →
      (∀ w ∈ enumC d σ, ∀ p, (wr x w p).length ≤ (wr x w (tr ps)).length →
        (encL (Vmsg (x, w, p))).length ≤ L) →
      (∀ w ∈ enumC d σ, (wr x w (tr ps)).length ≤ L) →
      Exec body Ω.Ret B n (.proc .ENC) u
        (update u .CNT (bin Wd (c + ((enumC d σ).filter fun w =>
          consP Vmsg x w [] ps && Vdec (x, w, tr ps)).length)))
  | 0, n, c, u, σ, hDC, hC, hCNT, hX, hT, hONE, hz, hn, hs, _, hV, hW => by
    refine .proc (.ifh ?_)
    rw [hDC]
    refine (exec_visitC hmsg hdec (B := B) (n := n) (L := L) hX hC hT hCNT hONE (hz .OK rfl)
      (hz .E rfl) (hz .WR rfl) (hz .WR2 rfl) (hz .T2 rfl) (hz .MC rfl) (hz .W rfl) (hz .O rfl)
      (hz .MO rfl) (hz .EQ rfl) (hz .Y1 rfl) (hz .Y2 rfl) (hz .CY rfl) (by omega) hL h1L hs
      (hV σ (by simp [enumC])) (hW σ (by simp [enumC]))).cast ?_
    simp only [enumC, List.filter_cons, List.filter_nil]
    split <;> simp_all
  | d + 1, n, c, u, σ, hDC, hC, hCNT, hX, hT, hONE, hz, hn, hs, hσ, hV, hW => by
    have hc := hs .CNT
    rw [hCNT, length_bin] at hc
    refine .proc (.ifh ?_)
    rw [hDC]
    change Exec body Ω.Ret B n (branch .C .DC .ENC) u _
    have hz1 : ∀ (v : Regs Reg) (r : Reg) (l : List Bool), (∀ r, scratchC r = true → v r = []) →
        scratchC r = false → ∀ r', scratchC r' = true → update v r l r' = [] := by
      intro v r l hv hr r' hr'
      rw [Function.update_apply]
      split_ifs with h
      · subst h; simp [hr] at hr'
      · exact hv r' hr'
    refine Exec.seq (exec_pop (B := B) _ (by omega) (Bd.mono (by bdt) (by omega))) ?_
    refine Exec.seq (exec_push (B := B) _ _ (by omega) (Bd.mono (by bdt) (by omega))) ?_
    refine Exec.seq (exec_ENC (L := L) (Wd := Wd) (x := x) (ps := ps) hL h1L d (n + 1) c _ (false :: σ)
      (by simp [Function.update_apply, hDC]) (by simp [Function.update_apply, hC])
      (by simp [Function.update_apply, hCNT]) (by simp [Function.update_apply, hX])
      (by simp [Function.update_apply, hT]) (by simp [Function.update_apply, hONE])
      (hz1 _ _ _ (hz1 _ _ _ hz rfl) rfl) (by omega) (by bdt) (by simp; omega)
      (fun w hw => hV w (by simp [enumC, hw])) (fun w hw => hW w (by simp [enumC, hw]))) ?_
    have hk1 := (enumC (d + 1) σ).length
    refine Exec.seq (exec_pop (B := B) _ (by omega) (Bd.mono (by bdt) (by omega))) ?_
    refine Exec.seq (exec_push (B := B) _ _ (by omega) (Bd.mono (by bdt) (by omega))) ?_
    refine Exec.seq (exec_ENC (L := L) (Wd := Wd) (x := x) (ps := ps) hL h1L d (n + 1) (c + ((enumC d (false :: σ)).filter fun w =>
        consP Vmsg x w [] ps && Vdec (x, w, tr ps)).length) _ (true :: σ)
      (by simp [Function.update_apply, hDC]) (by simp [Function.update_apply, hC])
      (by simp [Function.update_apply]) (by simp [Function.update_apply, hX])
      (by simp [Function.update_apply, hT]) (by simp [Function.update_apply, hONE])
      (hz1 _ _ _ (hz1 _ _ _ (hz1 _ _ _ (hz1 _ _ _ (hz1 _ _ _ hz rfl) rfl) rfl) rfl) rfl)
      (by omega) (by bdt) (by simp; omega)
      (fun w hw => hV w (by simp [enumC, hw])) (fun w hw => hW w (by simp [enumC, hw]))) ?_
    refine Exec.seq (exec_pop (B := B) _ (by omega) (Bd.mono (by bdt) (by omega))) ?_
    refine (exec_push (B := B) _ _ (by omega) (Bd.mono (by bdt) (by omega))).cast ?_
    funext r
    cases r <;> simp [Function.update_apply, enumC, List.filter_append, Nat.add_assoc,
      List.replicate_succ, *]


/-- **Valid transcripts.** At most `rnd` message–reply pairs, every entry of length at most
`cap`. -/
def Valid (cap rnd : ℕ) (ps : List (List Bool × List Bool)) : Prop :=
  ps.length ≤ rnd ∧ ∀ e ∈ tr ps, e.length ≤ cap

/-- **Size of the saved locals of one level.** `sblk cap Wd = 8 * cap + 4 * Wd + 12`. -/
def sblk (cap Wd : ℕ) : ℕ := 8 * cap + 4 * Wd + 12

/-- **Global bounds of a run.** The register bound $L$ dominates every encoded transcript, every
encoded verifier input, every message the verifier sends on a valid transcript, and the saved
locals of all levels. -/
structure GB (Vmsg : List Bool × List Bool × List (List Bool) → List Bool) (x : List Bool)
    (sv cap rnd Wd L : ℕ) : Prop where
  h1L : 1 ≤ L
  hWd : Wd = sv + 2
  hWdL : Wd + cap + sv + rnd + x.length ≤ L
  hrep : ∀ ps, Valid cap rnd ps → (rep ps).length ≤ L
  hwr : ∀ ps, Valid cap rnd ps → ∀ w : List Bool, w.length = sv → (wr x w (tr ps)).length ≤ L
  hV : ∀ ps, Valid cap rnd ps → ∀ w : List Bool, w.length = sv → ∀ p,
    (wr x w p).length ≤ (wr x w (tr ps)).length → (encL (Vmsg (x, w, p))).length ≤ L
  hSV : rnd * sblk cap Wd ≤ L

/-- **Registers left empty at the entry of `OPT`.** -/
def scratchO : Reg → Bool
  | .X | .NN | .S | .CAP | .RND | .WID | .ONE | .K | .T | .SV => false
  | _ => true

/-- **State at the entry of `OPT`.** The input, the unary parameters, the numeral $1$, the
remaining rounds $k$ in unary, the transcript $ps$ and the saved locals of the levels above;
every other register empty. -/
structure OptSt (x : List Bool) (sv cap rnd Wd L : ℕ) (u : Regs Reg)
    (ps : List (List Bool × List Bool)) (k : ℕ) : Prop where
  hX : u .X = x.reverse
  hS : u .S = List.replicate sv true
  hCAP : u .CAP = List.replicate cap true
  hWID : u .WID = List.replicate Wd true
  hONE : u .ONE = bin Wd 1
  hK : u .K = List.replicate k true
  hT : u .T = rep ps
  hSVl : (u .SV).length ≤ ps.length * sblk cap Wd
  hz : ∀ r, scratchO r = true → u r = []
  hs : Bd L u
  hlen : ps.length + k ≤ rnd
  hent : ∀ e ∈ tr ps, e.length ≤ cap

theorem bin_zero : ∀ w, bin w 0 = List.replicate w false
  | 0 => rfl
  | w + 1 => by simp [bin, bin_zero w, List.replicate_succ]

include hmsg hdec in
theorem exec_leaf {n L sv cap rnd Wd : ℕ} {x : List Bool} {u : Regs Reg}
    {ps : List (List Bool × List Bool)} (g : GB Vmsg x sv cap rnd Wd L) (hu : OptSt x sv cap rnd Wd L u ps 0)
    (hn : n + 4 * sv + 50 ≤ B) (hL : L + 20 ≤ B) :
    Exec body Ω.Ret B n leaf u (update u .VAL (bin Wd (optC cap sv Vmsg Vdec x ps 0))) := by
  obtain ⟨hX, hS, hCAP, hWID, hONE, hK, hT, hSVl, hz, hs, hlen, hent⟩ := hu
  have h1L := g.h1L
  have hWdL := g.hWdL
  have hval : Valid cap rnd ps := ⟨by omega, hent⟩
  have hCNT := hz .CNT rfl
  have hDC := hz .DC rfl
  have hVAL := hz .VAL rfl
  have hY1 := hz .Y1 rfl
  have hC := hz .C rfl
  refine Exec.seq (exec_fill (B := B) false (by decide) (by decide) (by decide) hY1 (by omega)
    (Bd.mono hs (by omega)) (Bd.mono (by bdt) (by omega))) ?_
  refine Exec.seq (exec_cp (B := B) (by decide) (by decide) (by decide) (by simp [hY1])
    (by omega) (Bd.mono (by bdt) (by omega)) (Bd.mono (by bdt) (by omega))) ?_
  have hz' : ∀ r, scratchC r = true → (update (update u .CNT (List.replicate (u .WID).length false
      ++ u .CNT)) .DC (u .S ++ u .DC)) r = [] := by
    intro r hr
    cases r <;> simp [scratchC] at hr <;> simp [Function.update_apply] <;> exact hz _ rfl
  refine Exec.seq (exec_ENC hmsg hdec (L := L) (Wd := Wd) (x := x) (ps := ps) hL h1L sv (n + 1)
    0 _ [] (by simp [Function.update_apply, hS, hDC]) (by simp [Function.update_apply, hC])
    (by simp [Function.update_apply, hWID, hCNT, bin_zero])
    (by simp [Function.update_apply, hX]) (by simp [Function.update_apply, hT])
    (by simp [Function.update_apply, hONE]) hz' (by omega) (by bdt) (by simp; omega)
    (fun w hw => g.hV ps hval w (by simpa using (mem_enumC sv [] w).1 hw))
    (fun w hw => g.hwr ps hval w (by simpa using (mem_enumC sv [] w).1 hw))) ?_
  refine Exec.seq (exec_clr (B := B) _ (by omega) (Bd.mono (by bdt) (by omega))) ?_
  refine (exec_mvo (B := B) (by decide) (by decide) (by decide) (by simp [hY1]) (by omega)
    (Bd.mono (by bdt) (by omega)) (Bd.mono (by bdt) (by omega))).cast ?_
  funext r
  cases r <;> simp [Function.update_apply, optC, *]

/-- **Locals of a round.** The state `u` with the sum, the maximum, the two enumeration depths,
the message and the reply of the current round set. -/
def locs (u : Regs Reg) (Wd sm mx dm da : ℕ) (m a : List Bool) : Regs Reg :=
  update (update (update (update (update (update u .SUM (bin Wd sm)) .MX (bin Wd mx)) .DM
    (List.replicate dm true)) .DA (List.replicate da true)) .M m) .A a

set_option hygiene false in
/-- Bounds every register of an explicit state built from `locs`, from the bound `hs` on the
base state and the length facts in the context. -/
scoped macro "bdtl" : tactic => `(tactic| (intro r; have hr := hs r; cases r <;>
  simp [Function.update_apply, locs, *] at hr ⊢ <;> omega))

/-- **Saved locals of a round.** -/
def svBlk (Wd sm mx dm da : ℕ) (m a : List Bool) : List Bool :=
  delimit a ++ delimit m ++ delimit (List.replicate da true) ++
    delimit (List.replicate dm true) ++ delimit (bin Wd mx) ++ delimit (bin Wd sm)

theorem length_svBlk (Wd sm mx dm da : ℕ) (m a : List Bool) :
    (svBlk Wd sm mx dm da m a).length = 2 * a.length + 2 * m.length + 2 * da + 2 * dm +
      4 * Wd + 6 := by
  simp [svBlk]; omega

theorem exec_visA1a {n L : ℕ} {v : Regs Reg} {m a sm mx t sv0 : List Bool}
    (hT : v .T = t) (hSV : v .SV = sv0) (hM : v .M = m) (hA : v .A = a) (hSUM : v .SUM = sm)
    (hMX : v .MX = mx) (hY1 : v .Y1 = []) (hn : n + 20 ≤ B) (hL : L + 20 ≤ B) (hs : Bd L v)
    (hT' : (delimit a ++ delimit m ++ t).length ≤ L)
    (hSV' : (delimit mx ++ delimit sm ++ sv0).length ≤ L) :
    Exec body Ω.Ret B n visA1a v
      (update (update (update (update v .T (delimit a ++ delimit m ++ t)) .SUM []) .MX [])
        .SV (delimit mx ++ delimit sm ++ sv0)) := by
  simp only [List.length_append, length_delimit] at hT' hSV'
  refine Exec.seq (exec_cpBlk (B := B) (by decide) (by decide) (by decide)
    (by simp [Function.update_apply, hY1]) (by omega) (Bd.mono hs (by omega))
    (Bd.mono (by bdt) (by omega))) ?_
  refine Exec.seq (exec_cpBlk (B := B) (by decide) (by decide) (by decide)
    (by simp [Function.update_apply, hY1]) (by omega) (Bd.mono (by bdt) (by omega))
    (Bd.mono (by bdt) (by omega))) ?_
  refine Exec.seq (exec_pushBlk (B := B) (by decide) (by decide) (by decide)
    (by simp [Function.update_apply, hY1]) (by omega) (Bd.mono (by bdt) (by omega))
    (Bd.mono (by bdt) (by omega))) ?_
  refine (exec_pushBlk (B := B) (by decide) (by decide) (by decide)
    (by simp [Function.update_apply, hY1]) (by omega) (Bd.mono (by bdt) (by omega))
    (Bd.mono (by bdt) (by omega))).cast ?_
  funext r
  cases r <;> simp [Function.update_apply, *]

theorem exec_visA1b {n L : ℕ} {v : Regs Reg} {m a dm da sv0 : List Bool}
    (hSV : v .SV = sv0) (hM : v .M = m) (hA : v .A = a) (hDM : v .DM = dm)
    (hDA : v .DA = da) (hY1 : v .Y1 = []) (hn : n + 20 ≤ B) (hL : L + 20 ≤ B) (hs : Bd L v)
    (hSV' : (delimit a ++ delimit m ++ delimit da ++ delimit dm ++ sv0).length ≤ L) :
    Exec body Ω.Ret B n visA1b v
      (update (update (update (update (update v .DM []) .DA []) .M []) .A [])
        .SV (delimit a ++ delimit m ++ delimit da ++ delimit dm ++ sv0)) := by
  simp only [List.length_append, length_delimit] at hSV'
  iterate 3
    refine Exec.seq (exec_pushBlk (B := B) (by decide) (by decide) (by decide)
      (by simp [Function.update_apply, hY1]) (by omega) (Bd.mono (by bdt) (by omega))
      (Bd.mono (by bdt) (by omega))) ?_
  refine (exec_pushBlk (B := B) (by decide) (by decide) (by decide)
    (by simp [Function.update_apply, hY1]) (by omega) (Bd.mono (by bdt) (by omega))
    (Bd.mono (by bdt) (by omega))).cast ?_
  funext r
  cases r <;> simp [Function.update_apply, *]

theorem exec_visA2a {n L : ℕ} {v : Regs Reg} {m a dm da rest : List Bool}
    (hSV : v .SV = delimit a ++ delimit m ++ delimit da ++ delimit dm ++ rest)
    (hM : v .M = []) (hA : v .A = []) (hDM : v .DM = []) (hDA : v .DA = []) (hY1 : v .Y1 = [])
    (hn : n + 20 ≤ B) (hL : L + 20 ≤ B) (hs : Bd L v) :
    Exec body Ω.Ret B n visA2a v
      (update (update (update (update (update v .SV rest) .A a) .M m) .DA da) .DM dm) := by
  have hb := hs .SV
  rw [hSV] at hb
  simp only [List.length_append, length_delimit] at hb
  refine Exec.seq (exec_popBlk (B := B) (L := L) (l := a)
    (rest := delimit m ++ delimit da ++ delimit dm ++ rest) (by decide) (by decide) (by decide)
    (by simp [hSV]) hY1 (by omega) (by omega) hs (by bdt)) ?_
  refine Exec.seq (exec_popBlk (B := B) (L := L) (l := m)
    (rest := delimit da ++ delimit dm ++ rest) (by decide) (by decide) (by decide)
    (by simp [Function.update_apply]) (by simp [Function.update_apply, hY1]) (by omega)
    (by omega) (by bdt) (by bdt)) ?_
  refine Exec.seq (exec_popBlk (B := B) (L := L) (l := da)
    (rest := delimit dm ++ rest) (by decide) (by decide) (by decide)
    (by simp [Function.update_apply]) (by simp [Function.update_apply, hY1]) (by omega)
    (by omega) (by bdt) (by bdt)) ?_
  refine (exec_popBlk (B := B) (L := L) (l := dm) (rest := rest) (by decide) (by decide)
    (by decide) (by simp [Function.update_apply]) (by simp [Function.update_apply, hY1])
    (by omega) (by omega) (by bdt) (by bdt)).cast ?_
  funext r
  cases r <;> simp [Function.update_apply, *]

theorem exec_visA2b {n L : ℕ} {v : Regs Reg} {m a mx sm rest t : List Bool}
    (hSV : v .SV = delimit mx ++ delimit sm ++ rest) (hT : v .T = delimit a ++ delimit m ++ t)
    (hMX : v .MX = []) (hSUM : v .SUM = []) (hY1 : v .Y1 = [])
    (hn : n + 20 ≤ B) (hL : L + 20 ≤ B) (hs : Bd L v) :
    Exec body Ω.Ret B n visA2b v
      (update (update (update (update v .SV rest) .MX mx) .SUM sm) .T t) := by
  have hb := hs .SV
  rw [hSV] at hb
  have hbT := hs .T
  rw [hT] at hbT
  simp only [List.length_append, length_delimit] at hb hbT
  refine Exec.seq (exec_popBlk (B := B) (L := L) (l := mx) (rest := delimit sm ++ rest)
    (by decide) (by decide) (by decide) (by simp [hSV]) hY1 (by omega) (by omega) hs
    (by bdt)) ?_
  refine Exec.seq (exec_popBlk (B := B) (L := L) (l := sm) (rest := rest) (by decide)
    (by decide) (by decide) (by simp [Function.update_apply]) (by simp [Function.update_apply, hY1])
    (by omega) (by omega) (by bdt) (by bdt)) ?_
  refine Exec.seq (exec_dropBlk (B := B) (L := L) (l := a) (rest := delimit m ++ t)
    (by simp [Function.update_apply, hT]) (by omega) (by omega) (by bdt)) ?_
  refine (exec_dropBlk (B := B) (L := L) (l := m) (rest := t)
    (by simp [Function.update_apply]) (by omega) (by omega) (by bdt)).cast ?_
  funext r
  cases r <;> simp [Function.update_apply, *]

theorem geAux_max {w a b : ℕ} (ha : a < 2 ^ w) (hb : b < 2 ^ w) :
    (bif geAux true (bin w a) (bin w b) then bin w a else bin w b) = bin w (max a b) := by
  rw [geAux_bin w a b true ha hb]
  by_cases hab : a = b
  · subst hab; simp
  · by_cases hlt : b < a
    · simp [hab, hlt, Nat.max_eq_left (le_of_lt hlt)]
    · simp [hab, hlt, Nat.max_eq_right (by omega : a ≤ b)]

/-- **Depth needed by `OPT`.** `dOpt cap sv k = k * (8 * cap + 200) + 4 * sv + 60`. -/
def dOpt (cap sv k : ℕ) : ℕ := k * (8 * cap + 200) + 4 * sv + 60

/-- **Specification of `OPT` on $k$ rounds.** From every state at the entry of `OPT` with a
transcript $ps$ and $k$ remaining rounds, and with depth budget `dOpt`, the procedure writes
the numeral of `optC ps k` into `VAL`. -/
def OptSpec (Ω : Oracle Bool) (Vmsg : List Bool × List Bool × List (List Bool) → List Bool)
    (Vdec : List Bool × List Bool × List (List Bool) → Bool) (x : List Bool)
    (sv cap rnd Wd L B k : ℕ) : Prop :=
  ∀ (ps : List (List Bool × List Bool)) (u : Regs Reg) (n : ℕ),
    OptSt x sv cap rnd Wd L u ps k → n + dOpt cap sv k ≤ B →
    Exec body Ω.Ret B n (.proc .OPT) u
      (update u .VAL (bin Wd (optC cap sv Vmsg Vdec x ps k)))

theorem exec_visitA {n L sv cap rnd Wd k sm mx dm da : ℕ} {x : List Bool} {u : Regs Reg}
    {ps : List (List Bool × List Bool)} {m a : List Bool}
    (g : GB Vmsg x sv cap rnd Wd L) (hOPT : OptSpec Ω Vmsg Vdec x sv cap rnd Wd L B k)
    (hu : OptSt x sv cap rnd Wd L u ps k) (hlen : ps.length + 1 + k ≤ rnd)
    (hm : m.length ≤ cap) (ha : a.length ≤ cap) (hdm : dm ≤ cap) (hda : da ≤ cap)
    (hmx : mx ≤ 2 ^ sv)
    (hn : n + dOpt cap sv k + 40 ≤ B) (hL : L + 20 ≤ B) :
    Exec body Ω.Ret B n visitA (locs u Wd sm mx dm da m a)
      (locs u Wd sm (max mx (optC cap sv Vmsg Vdec x (ps ++ [(m, a)]) k)) dm da m a) := by
  have h1L := g.h1L
  have hWdL := g.hWdL
  have hWd := g.hWd
  obtain ⟨hX, hS, hCAP, hWID, hONE, hK, hT, hSVl, hz, hs, hlen0, hent⟩ := hu
  set ps' := ps ++ [(m, a)] with hps'
  have hval' : Valid cap rnd ps' := ⟨by simp [ps']; omega, by
    intro e he; simp [ps', tr_append] at he
    rcases he with he | rfl | rfl
    · exact hent e he
    · exact hm
    · exact ha⟩
  have hrep' := g.hrep ps' hval'
  have hSVb : (ps.length + 1) * sblk cap Wd ≤ L :=
    le_trans (Nat.mul_le_mul_right _ (by omega)) g.hSV
  have hSVb' : ps.length * sblk cap Wd + sblk cap Wd ≤ L := by
    rw [Nat.add_mul, Nat.one_mul] at hSVb; exact hSVb
  simp only [sblk] at hSVb' hSVl
  rw [rep_append] at hrep'
  simp only [List.length_append, length_delimit] at hrep'
  have hloc : Bd L (locs u Wd sm mx dm da m a) := by
    simp only [locs]; bdt
  -- entering
  set u1 := update (update u .T (rep ps')) .SV (svBlk Wd sm mx dm da m a ++ u .SV) with hu1
  have hA1 : Exec body Ω.Ret B (n + 1) visA1 (locs u Wd sm mx dm da m a) u1 := by
    refine Exec.seq (exec_visA1a (B := B) (L := L) (t := rep ps) (sv0 := u .SV) (m := m) (a := a)
      (sm := bin Wd sm) (mx := bin Wd mx)
      (by simp [locs, Function.update_apply, hT]) (by simp [locs, Function.update_apply])
      (by simp [locs, Function.update_apply]) (by simp [locs, Function.update_apply])
      (by simp [locs, Function.update_apply]) (by simp [locs, Function.update_apply])
      (by simp [locs, Function.update_apply, hz .Y1 rfl]) (by omega) hL hloc
      (by simp; omega) (by simp; omega)) ?_
    refine (exec_visA1b (B := B) (L := L) (m := m) (a := a) (dm := List.replicate dm true)
      (da := List.replicate da true) (sv0 := delimit (bin Wd mx) ++ delimit (bin Wd sm) ++
      u .SV) (by simp [Function.update_apply]) (by simp [locs, Function.update_apply])
      (by simp [locs, Function.update_apply]) (by simp [locs, Function.update_apply])
      (by simp [locs, Function.update_apply]) (by simp [locs, Function.update_apply, hz .Y1 rfl])
      (by omega) hL (by simp only [locs] at hloc ⊢; bdt) (by simp; omega)).cast ?_
    funext r
    cases r <;> simp [u1, ps', locs, svBlk, Function.update_apply, rep_append, hT] <;>
      first | exact hz _ (by rfl) | exact (hz _ (by rfl)).symm
  have hu1 : OptSt x sv cap rnd Wd L u1 ps' k := by
    refine ⟨by simp [u1, hX], by simp [u1, hS], by simp [u1, hCAP], by simp [u1, hWID],
      by simp [u1, hONE], by simp [u1, hK], by simp [u1], ?_, ?_, ?_, by simp [ps']; omega,
      hval'.2⟩
    · simp only [u1, update_self, List.length_append, length_svBlk, ps', List.length_append,
        List.length_singleton, Nat.add_mul, Nat.one_mul, sblk]
      omega
    · intro r hr
      cases r <;> simp [scratchO] at hr <;> simp [u1, Function.update_apply] <;>
        exact hz _ (by rfl)
    · have hsv1 : (svBlk Wd sm mx dm da m a).length + (u .SV).length ≤ L := by
        rw [length_svBlk]; omega
      have hrp : (rep ps').length ≤ L := g.hrep ps' hval'
      simp only [u1]
      clear hWd
      bdt
  have hO := hOPT ps' u1 (n + 1) hu1 (by omega)
  set v := optC cap sv Vmsg Vdec x ps' k with hv
  have hvle : v ≤ 2 ^ sv := optC_le _ _ _ _ _ _ _
  have h2sv : 2 ^ sv < 2 ^ Wd := by rw [hWd]; exact Nat.pow_lt_pow_right (by omega) (by omega)
  set u4 := update (locs u Wd sm mx dm da m a) .VAL (bin Wd v) with hu4
  have hb4 : Bd L u4 := by
    simp only [u4, locs]; bdt
  have hA2 : Exec body Ω.Ret B (n + 1) visA2 (update u1 .VAL (bin Wd v)) u4 := by
    refine Exec.seq (exec_visA2a (B := B) (L := L) (m := m) (a := a)
      (dm := List.replicate dm true) (da := List.replicate da true)
      (rest := delimit (bin Wd mx) ++ delimit (bin Wd sm) ++ u .SV)
      (by simp [u1, svBlk, Function.update_apply])
      (by simp [u1, Function.update_apply, hz .M rfl])
      (by simp [u1, Function.update_apply, hz .A rfl])
      (by simp [u1, Function.update_apply, hz .DM rfl])
      (by simp [u1, Function.update_apply, hz .DA rfl])
      (by simp [u1, Function.update_apply, hz .Y1 rfl]) (by omega) hL
      ((hu1.hs).update _ (by simp; omega))) ?_
    refine (exec_visA2b (B := B) (L := L) (m := m) (a := a) (mx := bin Wd mx) (sm := bin Wd sm)
      (rest := u .SV) (t := rep ps)
      (by simp [Function.update_apply]) (by simp [u1, ps', Function.update_apply, rep_append])
      (by simp [u1, Function.update_apply, hz .MX rfl])
      (by simp [u1, Function.update_apply, hz .SUM rfl])
      (by simp [u1, Function.update_apply, hz .Y1 rfl]) (by omega) hL (by
        have h1 := (hu1.hs).update .VAL (l := bin Wd v) (by simp; omega)
        intro r; have hr := h1 r; have hr' := hs r
        cases r <;> simp [u1, Function.update_apply, svBlk] at hr hr' ⊢ <;> omega)).cast ?_
    funext r
    cases r <;> simp [u4, u1, locs, Function.update_apply, hT] <;>
      first | exact hz _ (by rfl) | exact (hz _ (by rfl)).symm
  have hmax := exec_maxB (body := body) (Ret := Ω.Ret) (B := B) (n := n + 1) (L := L) (s := u4)
    (a := .MX) (b := .VAL) (g := .G) (y1 := .Y1) (y2 := .Y2) (t := .Y3) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by simp [u4, locs, Function.update_apply, hz .G rfl])
    (by simp [u4, locs, Function.update_apply, hz .Y1 rfl])
    (by simp [u4, locs, Function.update_apply, hz .Y2 rfl])
    (by simp [u4, locs, Function.update_apply, hz .Y3 rfl]) (by omega) (by omega) h1L hb4
  have hMX : u4 .MX = bin Wd mx := by simp [u4, locs, Function.update_apply]
  have hVAL : u4 .VAL = bin Wd v := by simp [u4]
  rw [hMX, hVAL, geAux_max (by omega) (by omega)] at hmax
  have hclr := exec_clr (body := body) (Ret := Ω.Ret) (B := B) (n := n)
    (s := update u4 .MX (bin Wd (max mx v))) .VAL (by omega)
    (Bd.mono (hb4.update _ (by simp; omega)) (by omega))
  refine .seq hA1 (.seq hO (.seq hA2 (.seq hmax (hclr.cast ?_))))
  funext r
  cases r <;> simp [u4, locs, Function.update_apply] <;>
    first | exact hz _ (by rfl) | exact (hz _ (by rfl)).symm

theorem foldl_max_le {f : List Bool → ℕ} {c : ℕ} (hf : ∀ a, f a ≤ c) :
    ∀ (l : List (List Bool)) (mx : ℕ), mx ≤ c → l.foldl (fun acc a => max acc (f a)) mx ≤ c
  | [], _, h => h
  | a :: l, mx, h => foldl_max_le hf l _ (max_le h (hf a))

theorem mem_enumLE : ∀ (d : ℕ) (σ w : List Bool), w ∈ enumLE d σ → w.length ≤ σ.length + d
  | 0, σ, w, h => by simp [enumLE] at h; subst h; simp
  | d + 1, σ, w, h => by
    simp only [enumLE, List.mem_cons, List.mem_append] at h
    rcases h with rfl | h | h
    · omega
    · have := mem_enumLE d _ w h; simp at this; omega
    · have := mem_enumLE d _ w h; simp at this; omega

theorem exec_ENA {L sv cap rnd Wd k sm dm : ℕ} {x : List Bool} {u : Regs Reg}
    {ps : List (List Bool × List Bool)} {m : List Bool}
    (g : GB Vmsg x sv cap rnd Wd L) (hOPT : OptSpec Ω Vmsg Vdec x sv cap rnd Wd L B k)
    (hu : OptSt x sv cap rnd Wd L u ps k) (hlen : ps.length + 1 + k ≤ rnd)
    (hm : m.length ≤ cap) (hdm : dm ≤ cap) (hL : L + 20 ≤ B) :
    ∀ (da n mx : ℕ) (α : List Bool), α.length + da ≤ cap → mx ≤ 2 ^ sv →
      n + dOpt cap sv k + 4 * da + 50 ≤ B →
      Exec body Ω.Ret B n (.proc .ENA) (locs u Wd sm mx dm da m α)
        (locs u Wd sm ((enumLE da α).foldl (fun acc a =>
          max acc (optC cap sv Vmsg Vdec x (ps ++ [(m, a)]) k)) mx) dm da m α)
  | 0, n, mx, α, hα, hmx, hn => by
    have hs := hu.hs
    have hWdL := g.hWdL
    refine .proc (.seq (exec_visitA g hOPT hu hlen hm (by omega) hdm (by omega) hmx
      (by omega) hL) (.ifh ?_))
    have hh : ((locs u Wd sm (max mx (optC cap sv Vmsg Vdec x (ps ++ [(m, α)]) k)) dm 0 m α)
        .DA).head? = none := by simp [locs, Function.update_apply]
    rw [hh]
    exact (exec_skip (B := B) (by omega) (Bd.mono (by bdtl) (by omega))).cast (by simp [enumLE])
  | da + 1, n, mx, α, hα, hmx, hn => by
    have hs := hu.hs
    have hWdL := g.hWdL
    have hv : ∀ a, optC cap sv Vmsg Vdec x (ps ++ [(m, a)]) k ≤ 2 ^ sv :=
      fun a => optC_le _ _ _ _ _ _ _
    have hmx1 : max mx (optC cap sv Vmsg Vdec x (ps ++ [(m, α)]) k) ≤ 2 ^ sv := max_le hmx (hv α)
    refine .proc (.seq (exec_visitA g hOPT hu hlen hm (by omega) hdm (by omega) hmx
      (by omega) hL) (.ifh ?_))
    have hh : ((locs u Wd sm (max mx (optC cap sv Vmsg Vdec x (ps ++ [(m, α)]) k)) dm (da + 1) m
        α) .DA).head? = some true := by simp [locs, Function.update_apply, List.replicate_succ]
    rw [hh]
    change Exec body Ω.Ret B n (branch .A .DA .ENA) _ _
    refine Exec.seq (exec_pop (B := B) _ (by omega) (Bd.mono (by bdtl) (by omega))) ?_
    refine Exec.seq (exec_push (B := B) _ _ (by omega) (Bd.mono (by bdtl) (by omega))) ?_
    refine Exec.seq (Exec.cast_start (exec_ENA (sm := sm) g hOPT hu hlen hm hdm hL da (n + 1) _
      (false :: α) (by simp; omega) hmx1 (by omega)) ?_) ?_
    · funext r; cases r <;> simp [locs, Function.update_apply, List.replicate_succ]
    refine Exec.seq (exec_pop (B := B) _ (by omega) (Bd.mono (by bdtl) (by omega))) ?_
    refine Exec.seq (exec_push (B := B) _ _ (by omega) (Bd.mono (by bdtl) (by omega))) ?_
    refine Exec.seq (Exec.cast_start (exec_ENA (sm := sm) g hOPT hu hlen hm hdm hL da (n + 1)
      ((enumLE da (false :: α)).foldl (fun acc a =>
        max acc (optC cap sv Vmsg Vdec x (ps ++ [(m, a)]) k))
        (max mx (optC cap sv Vmsg Vdec x (ps ++ [(m, α)]) k)))
      (true :: α) (by simp; omega) (foldl_max_le hv (enumLE da (false :: α)) _ hmx1)
      (by omega)) ?_) ?_
    · funext r; cases r <;> simp [locs, Function.update_apply]
    refine Exec.seq (exec_pop (B := B) _ (by omega) (Bd.mono (by bdtl) (by omega))) ?_
    refine (exec_push (B := B) _ _ (by omega) (Bd.mono (by bdtl) (by omega))).cast ?_
    funext r
    cases r <;> simp [locs, Function.update_apply, enumLE, List.foldl_append, List.replicate_succ]

/-- **Locals of the message enumeration.** -/
def locsM (u : Regs Reg) (Wd sm dm : ℕ) (m : List Bool) : Regs Reg :=
  update (update (update u .SUM (bin Wd sm)) .DM (List.replicate dm true)) .M m

set_option hygiene false in
/-- Bounds every register of an explicit state built from `locsM`. -/
scoped macro "bdtm" : tactic => `(tactic| (intro r; have hr := hs r; cases r <;>
  simp [Function.update_apply, locsM, *] at hr ⊢ <;> omega))

/-- **Best reply value.** `best m = foldl (acc, a ↦ max acc (optC (ps ++ [(m, a)]) k)) 0` over
the replies in the order of `enumLE cap []`. -/
def best (cap sv : ℕ) (Vmsg : List Bool × List Bool × List (List Bool) → List Bool)
    (Vdec : List Bool × List Bool × List (List Bool) → Bool) (x : List Bool)
    (ps : List (List Bool × List Bool)) (k : ℕ) (m : List Bool) : ℕ :=
  (enumLE cap []).foldl (fun acc a => max acc (optC cap sv Vmsg Vdec x (ps ++ [(m, a)]) k)) 0

theorem exec_visitM {n L sv cap rnd Wd k sm dm : ℕ} {x : List Bool} {u : Regs Reg}
    {ps : List (List Bool × List Bool)} {m : List Bool}
    (g : GB Vmsg x sv cap rnd Wd L) (hOPT : OptSpec Ω Vmsg Vdec x sv cap rnd Wd L B k)
    (hu : OptSt x sv cap rnd Wd L u ps k) (hlen : ps.length + 1 + k ≤ rnd)
    (hm : m.length ≤ cap) (hdm : dm ≤ cap) (hL : L + 20 ≤ B)
    (hn : n + dOpt cap sv k + 4 * cap + 60 ≤ B) :
    Exec body Ω.Ret B n visitM (locsM u Wd sm dm m)
      (locsM u Wd (sm + best cap sv Vmsg Vdec x ps k m) dm m) := by
  have hs := hu.hs
  have hWdL := g.hWdL
  have h1L := g.h1L
  have hz := hu.hz
  have hWID := hu.hWID
  have hCAP := hu.hCAP
  have hMX := hz .MX rfl
  have hDA := hz .DA rfl
  have hA := hz .A rfl
  have hY1 := hz .Y1 rfl
  have hlA : ∀ a b, (addAux false (bin Wd a) (bin Wd b)).length = Wd := by
    intro a b; rw [addAux_bin, length_bin]
  refine Exec.seq (exec_fill (B := B) false (by decide) (by decide) (by decide)
    (by simp [locsM, Function.update_apply, hz .Y1 rfl]) (by omega)
    (Bd.mono (by simp only [locsM]; bdt) (by omega))
    (Bd.mono (by simp only [locsM]; bdt) (by omega))) ?_
  refine Exec.seq (exec_cp (B := B) (by decide) (by decide) (by decide)
    (by simp [locsM, Function.update_apply, hz .Y1 rfl]) (by omega)
    (Bd.mono (by simp only [locsM]; bdt) (by omega))
    (Bd.mono (by simp only [locsM]; bdt) (by omega))) ?_
  refine Exec.seq (Exec.cast_start (exec_ENA (sm := sm) g hOPT hu hlen hm hdm hL cap (n + 1) 0 []
    (by simp) (by simp) (by omega)) ?_) ?_
  · funext r
    cases r <;> simp [locs, locsM, Function.update_apply, bin_zero, hWID, hCAP] <;>
      first | exact hz _ (by rfl) | exact (hz _ (by rfl)).symm
  refine Exec.seq (exec_clr (B := B) _ (by omega) (Bd.mono (by bdtl) (by omega))) ?_
  refine Exec.seq (exec_addB (B := B) (L := L) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by simp [locs, Function.update_apply, hz .CY rfl])
    (by simp [locs, Function.update_apply, hz .Y1 rfl])
    (by simp [locs, Function.update_apply, hz .Y2 rfl])
    (by simp [locs, Function.update_apply]) (by omega) (by omega) h1L (by bdtl)) ?_
  refine (exec_clr (B := B) _ (by omega) (Bd.mono (by bdtl) (by omega))).cast ?_
  funext r
  cases r <;> simp [locs, locsM, Function.update_apply, addAux_bin, best] <;>
    first | exact hz _ (by rfl) | exact (hz _ (by rfl)).symm

theorem exec_ENM {L sv cap rnd Wd k : ℕ} {x : List Bool} {u : Regs Reg}
    {ps : List (List Bool × List Bool)}
    (g : GB Vmsg x sv cap rnd Wd L) (hOPT : OptSpec Ω Vmsg Vdec x sv cap rnd Wd L B k)
    (hu : OptSt x sv cap rnd Wd L u ps k) (hlen : ps.length + 1 + k ≤ rnd) (hL : L + 20 ≤ B) :
    ∀ (dm n sm : ℕ) (μ : List Bool), μ.length + dm ≤ cap →
      n + dOpt cap sv k + 4 * cap + 4 * dm + 70 ≤ B →
      Exec body Ω.Ret B n (.proc .ENM) (locsM u Wd sm dm μ)
        (locsM u Wd ((enumLE dm μ).foldl (fun acc m => acc + best cap sv Vmsg Vdec x ps k m)
          sm) dm μ)
  | 0, n, sm, μ, hμ, hn => by
    have hs := hu.hs
    have hWdL := g.hWdL
    refine .proc (.seq (exec_visitM g hOPT hu hlen (by omega) (by omega) hL (by omega))
      (.ifh ?_))
    have hh : ((locsM u Wd (sm + best cap sv Vmsg Vdec x ps k μ) 0 μ) .DM).head? = none := by
      simp [locsM, Function.update_apply]
    rw [hh]
    exact (exec_skip (B := B) (by omega) (Bd.mono (by bdtm) (by omega))).cast (by simp [enumLE])
  | dm + 1, n, sm, μ, hμ, hn => by
    have hs := hu.hs
    have hWdL := g.hWdL
    refine .proc (.seq (exec_visitM g hOPT hu hlen (by omega) (by omega) hL (by omega))
      (.ifh ?_))
    have hh : ((locsM u Wd (sm + best cap sv Vmsg Vdec x ps k μ) (dm + 1) μ) .DM).head? =
        some true := by simp [locsM, Function.update_apply, List.replicate_succ]
    rw [hh]
    change Exec body Ω.Ret B n (branch .M .DM .ENM) _ _
    refine Exec.seq (exec_pop (B := B) _ (by omega) (Bd.mono (by bdtm) (by omega))) ?_
    refine Exec.seq (exec_push (B := B) _ _ (by omega) (Bd.mono (by bdtm) (by omega))) ?_
    refine Exec.seq (Exec.cast_start (exec_ENM g hOPT hu hlen hL dm (n + 1)
      (sm + best cap sv Vmsg Vdec x ps k μ) (false :: μ) (by simp; omega) (by omega)) ?_) ?_
    · funext r; cases r <;> simp [locsM, Function.update_apply, List.replicate_succ]
    refine Exec.seq (exec_pop (B := B) _ (by omega) (Bd.mono (by bdtm) (by omega))) ?_
    refine Exec.seq (exec_push (B := B) _ _ (by omega) (Bd.mono (by bdtm) (by omega))) ?_
    refine Exec.seq (Exec.cast_start (exec_ENM g hOPT hu hlen hL dm (n + 1)
      ((enumLE dm (false :: μ)).foldl (fun acc m => acc + best cap sv Vmsg Vdec x ps k m)
        (sm + best cap sv Vmsg Vdec x ps k μ)) (true :: μ) (by simp; omega) (by omega)) ?_) ?_
    · funext r; cases r <;> simp [locsM, Function.update_apply]
    refine Exec.seq (exec_pop (B := B) _ (by omega) (Bd.mono (by bdtm) (by omega))) ?_
    refine (exec_push (B := B) _ _ (by omega) (Bd.mono (by bdtm) (by omega))).cast ?_
    funext r
    cases r <;> simp [locsM, Function.update_apply, enumLE, List.foldl_append, List.replicate_succ]

theorem foldl_add_eq (f : List Bool → ℕ) :
    ∀ (l : List (List Bool)) (c : ℕ), l.foldl (fun acc m => acc + f m) c = c + (l.map f).sum
  | [], c => by simp
  | a :: l, c => by rw [List.foldl_cons, foldl_add_eq f l]; simp; omega

theorem foldl_max_eq (f : List Bool → ℕ) :
    ∀ (l : List (List Bool)) (c : ℕ),
      l.foldl (fun acc a => max acc (f a)) c = max c ((l.map f).foldr max 0)
  | [], c => by simp
  | a :: l, c => by
    rw [List.foldl_cons, foldl_max_eq f l]; simp [Nat.max_assoc]

theorem optC_succ_eq (cap sv : ℕ) (Vmsg : List Bool × List Bool × List (List Bool) → List Bool)
    (Vdec : List Bool × List Bool × List (List Bool) → Bool) (x : List Bool)
    (ps : List (List Bool × List Bool)) (k : ℕ) :
    optC cap sv Vmsg Vdec x ps (k + 1) =
      (enumLE cap []).foldl (fun acc m => acc + best cap sv Vmsg Vdec x ps k m) 0 := by
  rw [foldl_add_eq, optC, Nat.zero_add]
  congr 1
  refine List.map_congr_left fun m _ => ?_
  rw [best, foldl_max_eq, Nat.zero_max]

theorem exec_optK {n L sv cap rnd Wd k : ℕ} {x : List Bool} {u : Regs Reg}
    {ps : List (List Bool × List Bool)}
    (g : GB Vmsg x sv cap rnd Wd L) (hOPT : OptSpec Ω Vmsg Vdec x sv cap rnd Wd L B k)
    (hu : OptSt x sv cap rnd Wd L u ps (k + 1)) (hL : L + 20 ≤ B)
    (hn : n + dOpt cap sv (k + 1) ≤ B) :
    Exec body Ω.Ret B n optK u
      (update u .VAL (bin Wd (optC cap sv Vmsg Vdec x ps (k + 1)))) := by
  have hs := hu.hs
  have hWdL := g.hWdL
  have hz := hu.hz
  have hK := hu.hK
  have hWID := hu.hWID
  have hCAP := hu.hCAP
  have hY1 := hz .Y1 rfl
  have hSUM := hz .SUM rfl
  have hDM := hz .DM rfl
  have hM := hz .M rfl
  have hVAL := hz .VAL rfl
  have hdk : dOpt cap sv (k + 1) = dOpt cap sv k + 8 * cap + 200 := by
    simp only [dOpt]; ring
  set u1 := update u .K (List.replicate k true) with hu1
  have hu1' : OptSt x sv cap rnd Wd L u1 ps k := by
    refine ⟨by simp [u1, hu.hX], by simp [u1, hu.hS], by simp [u1, hCAP], by simp [u1, hWID],
      by simp [u1, hu.hONE], by simp [u1], by simp [u1, hu.hT], by simpa [u1] using hu.hSVl,
      ?_, ?_, by have := hu.hlen; omega, hu.hent⟩
    · intro r hr
      cases r <;> simp [scratchO] at hr <;> simp [u1, Function.update_apply] <;>
        exact hz _ (by rfl)
    · simp only [u1]; bdt
  have hlen1 : ps.length + 1 + k ≤ rnd := by have := hu.hlen; omega
  refine Exec.seq (show Exec body Ω.Ret B (n + 1) (.pop .K) u u1 from
    (exec_pop (B := B) .K (by omega) (Bd.mono hs (by omega))).cast
    (by simp [u1, hK, List.replicate_succ])) ?_
  refine Exec.seq (exec_fill (B := B) false (by decide) (by decide) (by decide)
    (by simp [u1, Function.update_apply, hY1]) (by omega)
    (Bd.mono hu1'.hs (by omega)) (Bd.mono (by have hs := hu1'.hs; bdt) (by omega))) ?_
  refine Exec.seq (exec_cp (B := B) (by decide) (by decide) (by decide)
    (by simp [u1, Function.update_apply, hY1]) (by omega)
    (Bd.mono (by have hs := hu1'.hs; bdt) (by omega))
    (Bd.mono (by have hs := hu1'.hs; bdt) (by omega))) ?_
  refine Exec.seq (Exec.cast_start (exec_ENM g hOPT hu1' hlen1 hL cap (n + 1) 0 [] (by simp)
    (by omega)) ?_) ?_
  · funext r
    cases r <;> simp [u1, locsM, Function.update_apply, bin_zero, hWID, hCAP, hSUM, hDM, hM]
  have hs1 := hu1'.hs
  refine Exec.seq (exec_clr (B := B) _ (by omega)
    (Bd.mono (by have hs := hs1; bdtm) (by omega))) ?_
  refine Exec.seq (exec_mvo (B := B) (by decide) (by decide) (by decide)
    (by simp [locsM, Function.update_apply, u1, hY1]) (by omega)
    (Bd.mono (by have hs := hs1; bdtm) (by omega))
    (Bd.mono (by have hs := hs1; bdtm) (by omega))) ?_
  refine (exec_push (B := B) _ _ (by omega) (Bd.mono (by have hs := hs1; bdtm) (by omega))).cast ?_
  funext r
  cases r <;> simp [locsM, Function.update_apply, u1, optC_succ_eq, hK, List.replicate_succ,
    hSUM, hDM, hM, hVAL]

include hmsg hdec in
theorem exec_OPT {L sv cap rnd Wd : ℕ} {x : List Bool} (g : GB Vmsg x sv cap rnd Wd L)
    (hL : L + 20 ≤ B) : ∀ k, OptSpec Ω Vmsg Vdec x sv cap rnd Wd L B k
  | 0 => by
    intro ps u n hu hn
    refine .proc (.ifh ?_)
    rw [hu.hK]
    exact exec_leaf hmsg hdec g hu (by simp only [dOpt] at hn; omega) hL
  | k + 1 => by
    intro ps u n hu hn
    refine .proc (.ifh ?_)
    rw [hu.hK]
    exact exec_optK g (exec_OPT g hL k) hu hL hn

theorem horner_le (m : ℕ) : ∀ (cs : List ℕ) (v : ℕ),
    cs.foldl (fun A a => A * m + a) v ≤ (v + cs.sum) * (m + 1) ^ cs.length
  | [], v => by simp
  | c :: cs, v => by
    rw [List.foldl_cons]
    refine le_trans (horner_le m cs _) ?_
    have h1 : v * m + c + cs.sum ≤ (v + (c + cs.sum)) * (m + 1) := by
      rw [Nat.mul_succ, Nat.add_mul, Nat.add_mul]; omega
    refine le_trans (Nat.mul_le_mul_right _ h1) (le_of_eq ?_)
    simp only [List.sum_cons, List.length_cons, pow_succ]; ring

theorem bin_one (w : ℕ) : bin (w + 2) 1 = true :: false :: List.replicate w false := by
  simp [bin, bin_zero, List.replicate_succ]

theorem bin_pow : ∀ w, bin (w + 1) (2 ^ w) = List.replicate w false ++ [true]
  | 0 => rfl
  | w + 1 => by
    have h1 : 2 ^ (w + 1) / 2 = 2 ^ w := by rw [pow_succ]; omega
    have h2 : 2 ^ (w + 1) % 2 = 0 := by rw [pow_succ]; omega
    rw [bin, h1, h2, bin_pow w]
    simp [List.replicate_succ]

/-- **The values of the parameter polynomials.** `hv cs n = foldl (A, a ↦ A * n + a) 0 cs`. -/
def hv (cs : List ℕ) (n : ℕ) : ℕ := cs.foldl (fun A a => A * n + a) 0

theorem exec_main1 {n L : ℕ} {x : List Bool} {cs cq cr : List ℕ}
    (hn : n + 20 ≤ B) (hL : L + 20 ≤ B) (hxL : x.length ≤ L)
    (hcs : cs.sum * (x.length + 1) ^ cs.length ≤ L)
    (hcq : cq.sum * (x.length + 1) ^ cq.length ≤ L)
    (hcr : cr.sum * (x.length + 1) ^ cr.length ≤ L) :
    Exec body Ω.Ret B n (main1 cs cq cr) (update (fun _ => []) .X x.reverse)
      (update (update (update (update (update (fun _ => []) .X x.reverse) .NN
        (List.replicate x.length true)) .S (List.replicate (hv cs x.length) true)) .CAP
        (List.replicate (hv cq x.length) true)) .RND
        (List.replicate (hv cr x.length) true)) := by
  have hs : Bd L (update (fun _ => ([] : List Bool)) Reg.X x.reverse) := by
    intro r; by_cases h : r = .X
    · subst h; simp; omega
    · simp [Function.update_apply, h]
  have h1 := horner_le x.length cs 0
  have h2 := horner_le x.length cq 0
  have h3 := horner_le x.length cr 0
  simp only [Nat.zero_add] at h1 h2 h3
  refine Exec.seq (exec_fill (B := B) true (by decide) (by decide) (by decide) (by simp)
    (by omega) (Bd.mono hs (by omega)) (Bd.mono (by bdt) (by omega))) ?_
  refine Exec.seq (exec_horner (B := B) (L := L) (m := x.length) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) cs 0 _
    (by simp [Function.update_apply]) (by simp [Function.update_apply])
    (by simp [Function.update_apply]) (by simp [Function.update_apply]) (by bdt)
    (by simpa using hcs)) ?_
  refine Exec.seq (exec_horner (B := B) (L := L) (m := x.length) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) cq 0 _
    (by simp [Function.update_apply]) (by simp [Function.update_apply])
    (by simp [Function.update_apply]) (by simp [Function.update_apply])
    (by have := le_trans h1 hcs; bdt) (by simpa using hcq)) ?_
  refine (exec_horner (B := B) (L := L) (m := x.length) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) cr 0 _
    (by simp [Function.update_apply]) (by simp [Function.update_apply])
    (by simp [Function.update_apply]) (by simp [Function.update_apply])
    (by have := le_trans h1 hcs; have := le_trans h2 hcq; bdt) (by simpa using hcr)).cast ?_
  funext r
  cases r <;> simp [Function.update_apply, hv]

theorem exec_main2 {n L sv rnd : ℕ} {u : Regs Reg} (hS : u .S = List.replicate sv true)
    (hRND : u .RND = List.replicate rnd true) (hWID : u .WID = []) (hONE : u .ONE = [])
    (hK : u .K = []) (hY1 : u .Y1 = []) (hn : n + 20 ≤ B) (hL : L + 20 ≤ B)
    (hsv : sv + 2 ≤ L) (hrnd : rnd ≤ L) (hs : Bd L u) :
    Exec body Ω.Ret B n main2 u
      (update (update (update u .WID (List.replicate (sv + 2) true)) .ONE (bin (sv + 2) 1)) .K
        (List.replicate rnd true)) := by
  refine Exec.seq (exec_cp (B := B) (by decide) (by decide) (by decide) hY1 (by omega)
    (Bd.mono hs (by omega)) (Bd.mono (by bdt) (by omega))) ?_
  refine Exec.seq (exec_push (B := B) _ _ (by omega) (Bd.mono (by bdt) (by omega))) ?_
  refine Exec.seq (exec_push (B := B) _ _ (by omega) (Bd.mono (by bdt) (by omega))) ?_
  refine Exec.seq (exec_fill (B := B) false (by decide) (by decide) (by decide)
    (by simp [Function.update_apply, hY1]) (by omega) (Bd.mono (by bdt) (by omega))
    (Bd.mono (by bdt) (by omega))) ?_
  refine Exec.seq (exec_push (B := B) _ _ (by omega) (Bd.mono (by bdt) (by omega))) ?_
  refine Exec.seq (exec_push (B := B) _ _ (by omega) (Bd.mono (by bdt) (by omega))) ?_
  refine (exec_cp (B := B) (by decide) (by decide) (by decide)
    (by simp [Function.update_apply, hY1]) (by omega) (Bd.mono (by bdt) (by omega))
    (Bd.mono (by bdt) (by omega))).cast ?_
  funext r
  cases r <;> simp [Function.update_apply, bin_one, List.replicate_succ, *]

theorem exec_main3 {n L Wd v : ℕ} {u : Regs Reg} (hVAL : u .VAL = bin Wd v) (hV3 : u .V3 = [])
    (hCY : u .CY = []) (hY1 : u .Y1 = []) (hY2 : u .Y2 = []) (hn : n + 20 ≤ B)
    (hL : L + 20 ≤ B) (h1L : 1 ≤ L) (hs : Bd L u) :
    Exec body Ω.Ret B n main3 u (update u .V3 (bin Wd (v + v + v))) := by
  have hb := hs .VAL
  rw [hVAL, length_bin] at hb
  have hlA : ∀ a b, (addAux false (bin Wd a) (bin Wd b)).length = Wd := by
    intro a b; rw [addAux_bin, length_bin]
  refine Exec.seq (exec_cp (B := B) (by decide) (by decide) (by decide) hY1 (by omega)
    (Bd.mono hs (by omega)) (Bd.mono (by bdt) (by omega))) ?_
  refine Exec.seq (exec_addB (B := B) (L := L) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by simp [Function.update_apply, hCY])
    (by simp [Function.update_apply, hY1]) (by simp [Function.update_apply, hY2])
    (by simp [Function.update_apply, hVAL, hV3]) (by omega) (by omega) h1L (by bdt)) ?_
  refine (exec_addB (B := B) (L := L) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by simp [Function.update_apply, hCY])
    (by simp [Function.update_apply, hY1]) (by simp [Function.update_apply, hY2])
    (by simp [Function.update_apply, hVAL, hV3, addAux_bin]) (by omega) (by omega) h1L
    (by bdt)).cast ?_
  funext r
  cases r <;> simp [Function.update_apply, addAux_bin, *]

theorem exec_main4 {n L sv a : ℕ} {u : Regs Reg} (hS : u .S = List.replicate sv true)
    (hV3 : u .V3 = bin (sv + 2) a) (hTH : u .TH = []) (hRES : u .RES = []) (hY1 : u .Y1 = [])
    (hY2 : u .Y2 = []) (hY3 : u .Y3 = []) (hn : n + 20 ≤ B) (hL : L + 20 ≤ B)
    (hsv : sv + 2 ≤ L) (hs : Bd L u) :
    Exec body Ω.Ret B n main4 u
      (update (update u .TH (bin (sv + 2) (2 ^ (sv + 1)))) .RES
        [geAux true (bin (sv + 2) a) (bin (sv + 2) (2 ^ (sv + 1)))]) := by
  have h1L : 1 ≤ L := by omega
  have hTHv : bin (sv + 2) (2 ^ (sv + 1)) = false :: (List.replicate sv false ++ [true]) := by
    rw [bin_pow]; simp [List.replicate_succ]
  refine Exec.seq (exec_push (B := B) _ _ (by omega) (Bd.mono (by bdt) (by omega))) ?_
  refine Exec.seq (exec_fill (B := B) false (by decide) (by decide) (by decide)
    (by simp [Function.update_apply, hY1]) (by omega) (Bd.mono (by bdt) (by omega))
    (Bd.mono (by bdt) (by omega))) ?_
  refine Exec.seq (exec_push (B := B) _ _ (by omega) (Bd.mono (by bdt) (by omega))) ?_
  refine (exec_geB (B := B) (L := L) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by simp [Function.update_apply, hRES])
    (by simp [Function.update_apply, hY1]) (by simp [Function.update_apply, hY2])
    (by simp [Function.update_apply, hY3]) (by omega) (by omega) h1L (by bdt)).cast ?_
  funext r
  cases r <;> simp [Function.update_apply, hTHv, *]

include hmsg hdec in
theorem exec_mainC {L : ℕ} {x : List Bool} {cs cq cr : List ℕ}
    (g : GB Vmsg x (hv cs x.length) (hv cq x.length) (hv cr x.length) (hv cs x.length + 2) L)
    (hL : L + 20 ≤ B)
    (hn : 40 + dOpt (hv cq x.length) (hv cs x.length) (hv cr x.length) ≤ B)
    (hcs : cs.sum * (x.length + 1) ^ cs.length ≤ L)
    (hcq : cq.sum * (x.length + 1) ^ cq.length ≤ L)
    (hcr : cr.sum * (x.length + 1) ^ cr.length ≤ L) :
    ∃ s', Exec body Ω.Ret B 0 (mainC cs cq cr) (update (fun _ => []) .X x.reverse) s' ∧
      (s' .RES).head? = some (decide (2 * 2 ^ hv cs x.length ≤
        3 * optC (hv cq x.length) (hv cs x.length) Vmsg Vdec x [] (hv cr x.length))) := by
  set sv := hv cs x.length with hsv
  set cap := hv cq x.length with hcap
  set rnd := hv cr x.length with hrnd
  have hWdL := g.hWdL
  have h1L := g.h1L
  have hm1 := exec_main1 (Ω := Ω) (B := B) (n := 1) (L := L) (x := x) (cs := cs) (cq := cq)
    (cr := cr) (by omega) hL (by omega) hcs hcq hcr
  set s1 := update (update (update (update (update (fun _ => ([] : List Bool)) Reg.X x.reverse)
    .NN (List.replicate x.length true)) .S (List.replicate sv true)) .CAP
    (List.replicate cap true)) .RND (List.replicate rnd true) with hs1
  have hb1 : Bd L s1 := by
    intro r; cases r <;> simp [s1, Function.update_apply] <;> omega
  have hm2 := exec_main2 (Ω := Ω) (B := B) (n := 1) (L := L) (u := s1) (sv := sv) (rnd := rnd)
    (by simp [s1]) (by simp [s1]) (by simp [s1]) (by simp [s1]) (by simp [s1]) (by simp [s1])
    (by omega) hL (by omega) (by omega) hb1
  set s2 := update (update (update s1 .WID (List.replicate (sv + 2) true)) .ONE
    (bin (sv + 2) 1)) .K (List.replicate rnd true) with hs2
  have hst : OptSt x sv cap rnd (sv + 2) L s2 [] rnd := by
    refine ⟨by simp [s2, s1], by simp [s2, s1], by simp [s2, s1], by simp [s2],
      by simp [s2], by simp [s2], by simp [s2, s1, rep], by simp [s2, s1], ?_, ?_,
      by simp, by simp⟩
    · intro r hr
      cases r <;> simp [scratchO] at hr <;> simp [s2, s1, Function.update_apply]
    · intro r; cases r <;> simp [s2, s1, Function.update_apply] <;> omega
  have hO := exec_OPT hmsg hdec g hL rnd [] s2 1 hst (by omega)
  set v := optC cap sv Vmsg Vdec x [] rnd with hvdef
  have hvle : v ≤ 2 ^ sv := optC_le _ _ _ _ _ _ _
  have hb3 : Bd L (update s2 .VAL (bin (sv + 2) v)) := by
    intro r; cases r <;> simp [s2, s1, Function.update_apply] <;> omega
  have hm3 := exec_main3 (Ω := Ω) (B := B) (n := 1) (L := L) (Wd := sv + 2) (v := v)
    (u := update s2 .VAL (bin (sv + 2) v)) (by simp) (by simp [s2, s1]) (by simp [s2, s1])
    (by simp [s2, s1]) (by simp [s2, s1]) (by omega) hL h1L hb3
  have hb4 : Bd L (update (update s2 .VAL (bin (sv + 2) v)) .V3 (bin (sv + 2) (v + v + v))) := by
    intro r; cases r <;> simp [s2, s1, Function.update_apply] <;> omega
  have hm4 := exec_main4 (Ω := Ω) (B := B) (n := 0) (L := L) (sv := sv) (a := v + v + v)
    (u := update (update s2 .VAL (bin (sv + 2) v)) .V3 (bin (sv + 2) (v + v + v)))
    (by simp [s2, s1]) (by simp) (by simp [s2, s1]) (by simp [s2, s1]) (by simp [s2, s1])
    (by simp [s2, s1]) (by simp [s2, s1]) (by omega) hL (by omega) hb4
  refine ⟨_, .seq hm1 (.seq hm2 (.seq hO (.seq hm3 hm4))), ?_⟩
  have hp1 : 2 ^ (sv + 1) < 2 ^ (sv + 2) := Nat.pow_lt_pow_right (by omega) (by omega)
  have hp2 : 2 ^ (sv + 2) = 4 * 2 ^ sv := by rw [pow_add]; ring
  have hp3 : 2 ^ (sv + 1) = 2 * 2 ^ sv := by rw [pow_succ]; ring
  simp only [update_self, List.head?_cons]
  rw [geAux_bin _ _ _ _ (by omega) hp1]
  congr 1
  by_cases h : v + v + v = 2 ^ (sv + 1)
  · simp [h]; omega
  · simp only [h, if_false]
    rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
    omega

end Cslib.Complexity.InteractiveProofs.IPSubsetPSPACE
