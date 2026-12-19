/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Hindsight cost for a comparator that pays to change experts -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.SwitchFeeHindsight

/-- **Realizable tracking losses.** A list of pairs of stage losses is stored most recent
first. The comparator uses one of two experts at each stage; a switch from the preceding
stage costs $c$. With no stages both formal terminal states have loss zero, so the first
expert is free to choose when $c≥0$. On a nonempty list a loss is realizable in terminal
state $i$ if it arises from a realizable predecessor by adding the current loss and switch
charge. On the first actual stage the formal predecessor is required to equal
the chosen expert; an initial switch fee is never collected.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §18.2, p. 315, uses the cumulative loss of a
fixed expert. The fee-charging comparator and its path-cost convention are defined here. -/
def PathLoss (c : ℝ) : List (Bool → ℝ) → Bool → ℝ → Prop
  | [], _, z => z=0
  | l::ls, i, z => ∃ j w, PathLoss c ls j w ∧ (ls.isEmpty = true → j=i) ∧
      z=w + l i + (if j=i then 0 else c)

/-- **Conditional optimum recursion.** For each final expert, add its current loss to the
lesser of continuing with that expert and changing from the other expert for fee $c$. Both
boundary values are zero. The inputs are ordered most recent first; earlier costs are thus
processed before the current pair by this recursion.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §18.2, p. 315, measures the retrospective loss of
each expert. This conditional recursion for a switching comparator is defined here. -/
def cost (c : ℝ) : List (Bool → ℝ) → Bool → ℝ
  | [], _ => 0
  | l::ls, i => l i + min (cost c ls i) (cost c ls (!i) + c)

/-- **The recursion attains the least path cost.** For every finite loss history and each
specified terminal expert, the conditional value equals the minimum over all comparator
histories ending there, with a fee whenever adjacent states differ. The two predecessor
choices include a stay and a switch, so this is not restricted to a bounded number of
changes. At a tie either minimizing predecessor may be used.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §18.2, p. 315, compares to a fixed expert. The
exact retrospective optimization over fee-charging paths is proved here. -/
theorem least_cost (c : ℝ) (hc : 0 ≤ c) (ls : List (Bool → ℝ)) (i : Bool) :
    IsLeast {z | PathLoss c ls i z} (cost c ls i) := by
  induction ls generalizing i with
  | nil => exact ⟨rfl, fun _ h => le_of_eq h.symm⟩
  | cons l ls ih =>
    constructor
    · change ∃ j w, _ ∧ _ ∧ _; by_cases h : cost c ls i ≤ cost c ls (!i) + c
      · exact ⟨i, _, (ih i).1, fun _ => rfl, by rw [cost, min_eq_left h]; simp [add_comm]⟩
      · refine ⟨!i, _, (ih (!i)).1, ?_, ?_⟩
        · intro empty; cases ls with
          | nil => simp [cost, hc] at h
          | cons _ _ => simp at empty
        · rw [cost, min_eq_right (le_of_not_ge h)]; simp; ring
    · rintro _ ⟨j, w, prev, _, rfl⟩; have le := (ih j).2 prev
      by_cases eq : j=i
      · subst j; simp only [cost, ite_true, add_zero]
        linarith [min_le_left (cost c ls i) (cost c ls (!i) + c)]
      · have flip : j = !i := by cases i <;> cases j <;> simp_all
        subst j; simp only [cost, ite_eq_right eq]
        linarith [min_le_right (cost c ls i) (cost c ls (!i) + c)]

/-- **Clipped loss difference and forced predecessor.** Let $D$ be the old conditional loss
ending at the second expert minus that ending at the first. With fee $c≥0$, the new difference
is the new stage-loss difference plus $D$ clipped to $[-c,c]$. When $D>c$, both terminal
states strictly prefer the first expert as predecessor; when $D<-c$ both strictly prefer
the second. Thus all larger gaps on the same side have the same effect on the new difference.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §18.2, p. 315, uses cumulative expert losses.
Clipping and predecessor saturation in the switching benchmark are derived here. -/
theorem clipped (c : ℝ) (hc : 0 ≤ c) (l : Bool → ℝ) (ls : List (Bool → ℝ)) :
    let A := cost c ls false; let B := cost c ls true; let D := B - A
    cost c (l::ls) true - cost c (l::ls) false = l true - l false + max (-c) (min D c) ∧
      (c < D → A < B + c ∧ A + c < B) ∧ (D < -c → B + c < A ∧ B < A + c) := by
  intro A B D; change l true + min B (A + c) - (l false + min A (B + c)) = _ ∧ _
  dsimp only [D]; constructor
  · simp only [min_def, max_def]; split_ifs <;> linarith
  · constructor <;> intro h <;> constructor <;> linarith

end MathlibExt.GameTheory.SwitchFeeHindsight
