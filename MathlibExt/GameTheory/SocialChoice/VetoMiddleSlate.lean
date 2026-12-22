/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Security values in an ordered-slate veto game -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.VetoMiddleSlate
open Finset

private def skip (i j : ℕ) := if j < i then j else j + 1

/-- **A player's security test in a sequential veto game.** Begin with $k$ plus the number
of scheduled vetoes many alternatives. Their scores appear in nondecreasing order in a
table $x$, starting at index zero; later entries are unused. A scheduled player publicly
removes any one remaining alternative. At the end the maximizer wants the sum of the $k$
surviving scores to be at least $v$, and the minimizer wants it to be at most $v$. A player
can force its bound if it can choose at its own nodes and withstand every opposing choice.
True denotes the maximizer. Equal scores may belong to distinct alternatives.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Theorem 6.1.7, p. 118, concerns finite games
of perfect information. The scheduled veto security test is defined here. -/
def Forces (side : Bool) (k : ℕ) (v : ℝ) : List Bool → (ℕ → ℝ) → Prop
  | [], x => if side then v ≤ ∑ j ∈ range k, x j else (∑ j ∈ range k, x j) ≤ v
  | b::w, x => if side=b then
      ∃ i < k + w.length + 1, Forces side k v w (fun j => x (if j < i then j else j + 1))
      else ∀ i < k + w.length + 1, Forces side k v w (fun j => x (if j < i then j else j + 1))

/-- **The surviving middle slate determines both players' security levels.** If the
remaining veto schedule gives $r$ moves to the maximizer and $s$ to the minimizer, the
value is the sum of the $k$ consecutive scores at indices $r$ through $r+k-1$. The sum is
zero if $k=0$. The maximizer can force exactly the lower bounds up to that value, and the
minimizer exactly the upper bounds from that value onward. This applies to every remaining
sorted slate and schedule, regardless of the earlier play or the order of the vetoes.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Theorem 6.1.7, p. 118, gives pure equilibrium
existence in finite perfect-information games. The explicit veto value is proved here. -/
theorem security (w : List Bool) (x : ℕ → ℝ) (sorted : Monotone x) (k : ℕ) (v : ℝ) :
    let value := ∑ j ∈ range k, x (w.count true + j)
    (Forces true k v w x ↔ v ≤ value) ∧ (Forces false k v w x ↔ value ≤ v) := by
  induction w generalizing x with
  | nil => simp [Forces]
  | cons b w ih =>
    let r := w.count true; let last := k + w.length
    let X := fun i => ∑ j ∈ range k, x (skip i (r + j))
    let low := ∑ j ∈ range k, x (r + j); let high := ∑ j ∈ range k, x (r + j + 1)
    have next i := ih (fun j => x (skip i j))
      (fun a b le => sorted (by dsimp [skip]; split_ifs <;> omega))
    have l i : low ≤ X i := sum_le_sum fun j _ => sorted (by dsimp [skip]; split_ifs <;> omega)
    have h i : X i ≤ high := sum_le_sum fun j _ => sorted (by dsimp [skip]; split_ifs <;> omega)
    have L : X last=low := by
      apply sum_congr rfl; intro j hj; have lt := mem_range.mp hj
      have z := List.count_le_length (a := true) (l := w)
      simp [skip, show r + j < last by dsimp [r, last]; omega]
    have H : X 0=high := by simp [X, high, skip]
    cases b
    · change (Forces true k v (false::w) x ↔ v ≤ _) ∧ _
      simp only [List.count_cons, beq_iff_eq, ite_false,
        Nat.add_zero, Bool.false_eq_true,
        Bool.true_eq_false, Forces, ite_true] at ⊢
      constructor
      · constructor
        · intro all
          exact ((next last).1.mp (all last (Nat.lt_succ_self _)) : v ≤ X last) |>.trans_eq L
        · intro le i _; exact (next i).1.mpr (le.trans (l i))
      · constructor
        · rintro ⟨i, _, ok⟩; exact (l i).trans ((next i).2.mp ok)
        · intro le; exact ⟨last, Nat.lt_succ_self _, (next last).2.mpr (L.trans_le le)⟩
    · have val : (∑ j ∈ range k, x ((true::w).count true + j))=high := by
        apply sum_congr rfl; intro j _; congr 1; simp [r]; omega
      rw [val]; change (Forces true k v (true::w) x ↔ v ≤ high) ∧ _
      constructor
      · constructor
        · rintro ⟨i, _, ok⟩; exact ((next i).1.mp ok).trans (h i)
        · intro le; exact ⟨0, Nat.zero_lt_succ _, (next 0).1.mpr (le.trans_eq H.symm)⟩
      · constructor
        · intro all; exact H.symm.trans_le ((next 0).2.mp (all 0 (Nat.zero_lt_succ _)))
        · intro le i _; exact (next i).2.mpr ((h i).trans le)

end MathlibExt.GameTheory.VetoMiddleSlate
