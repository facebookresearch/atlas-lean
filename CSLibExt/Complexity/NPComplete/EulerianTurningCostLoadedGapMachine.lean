/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostGapWireRows

/-!
# Printing a gap using the persistent network width

The wire-loop count is a temporary copy of the width. After printing a gap the width and both
addresses are preserved, and the loop counter is cleared so the next gap can reuse it.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine

open Function MetaMathlibExt.BitstringEncoding MetaMathlibExt.TM2Program
open Cslib.Complexity.PolynomialEncoding
open StackProgram.Code.Partial StackWords

variable {K : Type} [DecidableEq K]

/-- The inside gap layout among the persistent-width program's registers. -/
def containedGapLayout (l : Fin 20 ↪ K) : Fin 19 ↪ K :=
  (Fin.castLEEmb (by decide : 19 ≤ 20)).trans l

/-- Copy the width at 19 to loop counter 16, run the gap, then reclaim the temporary count. -/
noncomputable def emitLoadedGap (l : Fin 20 ↪ K) : Program K Unit :=
  bind (copy (l 19) (l 16) (l 18)) fun _ =>
    bind (emitGapWireRows (containedGapLayout l)) (fun _ => clear (l 16))

/-- The charged cost of one loaded gap includes copying and reclaiming the width. -/
def loadedGapBound (n N : ℕ) := n * (gapWireBound N + 3 * N + 8) + 4 * n + 5

/-- A complete width-preserving gap print; only the reverse row accumulator changes. -/
theorem emitLoadedGap_run (l : Fin 20 ↪ K) (S : Store K) (left right : LayerAddress)
    (n N : ℕ) (hL : left.Bounded N) (hR : right.Bounded N) (hn : n ≤ N)
    (hl : left.Loaded (gapRowAddress false (containedGapLayout l)) S)
    (hr : right.Loaded (gapRowAddress true (containedGapLayout l)) S)
    (hWidth : S (l 19) = cnt true n) (h₆ : S (l 6) = [])
    (he : ∀ i : Fin 20, (7 ≤ i.val ∧ i.val < 15) ∨ (16 ≤ i.val ∧ i.val < 19) → S (l i) = []) :
    Works (emitLoadedGap l) (loadedGapBound n N) S
      (some ((), update S (l 15)
        ((bitEncode (gapWireRows left right n)).reverse ++ S (l 15)))) := by
  let p := containedGapLayout l
  let T := update S (l 16) (cnt true n)
  let w := (bitEncode (gapWireRows left right n)).reverse ++ S (l 15)
  let U := update T (l 15) w
  have ne {i j : Fin 20} (h : i ≠ j) : l i ≠ l j := fun e => h (l.injective e)
  have hCopy := addUnary_run (l 19) (l 16) (l 18) (ne (by decide)) (ne (by decide))
    (ne (by decide)) S n 0 hWidth (he 16 (by decide)) (he 18 (by decide))
  rw [Nat.add_zero] at hCopy
  have ht (i : Fin 20) (hi : i ≠ 16) : T (l i) = S (l i) := update_of_ne (ne hi) _ _
  have htL : left.Loaded (gapRowAddress false p) T :=
    ⟨(ht 0 (by decide)).trans hl.1, (ht 1 (by decide)).trans hl.2.1,
      (ht 2 (by decide)).trans hl.2.2⟩
  have htR : right.Loaded (gapRowAddress true p) T :=
    ⟨(ht 3 (by decide)).trans hr.1, (ht 4 (by decide)).trans hr.2.1,
      (ht 5 (by decide)).trans hr.2.2⟩
  have htWork (i : Fin 16) (hi : 7 ≤ i.val) (hi' : i.val < 15) :
      T (p (Fin.castLE (by decide) i)) = [] := by
    let j : Fin 20 := ⟨i.val, by have := i.isLt; omega⟩
    have hne : j ≠ 16 := fun hu => by
      have hv := congrArg Fin.val hu
      change i.val = 16 at hv
      omega
    exact (ht j hne).trans (he j (Or.inl ⟨hi, hi'⟩))
  have hGap := emitGapWireRows_run p T left right n N hL hR hn htL htR
    (update_self _ _ _) ((ht 17 (by decide)).trans (he 17 (by decide)))
    ((ht 6 (by decide)).trans h₆) ((ht 18 (by decide)).trans (he 18 (by decide))) htWork
  have ht₁₅ : T (p 15) = S (l 15) := ht 15 (by decide)
  rw [ht₁₅] at hGap
  have hClear := clear_run (l 16) U
  have hu : U (l 16) = cnt true n :=
    (update_of_ne (ne (by decide)) _ _).trans (update_self _ _ _)
  have huLen : (U (l 16)).length = n := by simp [hu, cnt]
  have huStore : update U (l 16) [] = update S (l 15) w := by
    simp only [U, T]
    rw [update_comm (ne (show (15 : Fin 20) ≠ 16 by decide)), update_idem,
      ← he 16 (by decide), update_eq_self]
  rw [huLen, huStore] at hClear
  have h := bind_some (q := fun _ => bind (emitGapWireRows p) (fun _ => clear (l 16)))
    hCopy (bind_some (q := fun _ => clear (l 16)) hGap hClear)
  refine h.mono ?_
  dsimp only [loadedGapBound]
  omega

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine
