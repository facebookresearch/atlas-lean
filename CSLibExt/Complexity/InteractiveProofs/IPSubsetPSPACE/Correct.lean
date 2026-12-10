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

theorem length_encL (l : List Bool) : (encL l).length = 3 * l.length := by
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

end Cslib.Complexity.InteractiveProofs.IPSubsetPSPACE
