/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # A middle creditor's ranking of two estate division rules -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.MiddleCreditorRuleReversal

/-- **Common award level for three ordered claims.** For claims $a≤b≤c$ and estate
$E$ between zero and their sum, pay each creditor the smaller of their claim and
the level below. Equal losses instead uses the same cap on the unpaid amounts,
applying the level to the shortfall rather than the available estate.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 11.2.1, p. 198, specifies
claims and an estate. The three-claim level formula is given here. -/
def level (a b E : ℝ) := if E≤3 * a then E / 3 else if E≤a + 2 * b then (E - a) / 2 else E - a - b

/-- **A middle creditor switches twice between equal awards and equal losses.**
Suppose $0<a$, $3a<b<c$, and $h=c-b<a$. For each estate strictly between zero and
$T=a+b+c$, both capped rules distribute the entire available estate. The middle
creditor strictly prefers equal losses precisely between $3h$ and $T-3h$. Outside
that closed interval equal awards pay strictly more, and the two payments agree
exactly at the two distinct interior boundary estates.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 11.2.1, p. 198, sets out estate
feasibility. The comparison and its two reversals are derived here. -/
theorem preference (a b c : ℝ) (small : 0 < a) (apart : 3 * a < b) (order : b < c)
    (close : c - b < a) :
    let T := a + b + c; let L := 3 * (c - b); let U := T - L
    let award := fun E i => min i (level a b E)
    let loss := fun E i => i - award (T - E) i
    0<L ∧ L<U ∧ U<T ∧ ∀ E ∈ Set.Ioo (0 : ℝ) T,
      award E a + award E b + award E c=E ∧ loss E a + loss E b + loss E c=E ∧
      (award E b<loss E b ↔ L<E ∧ E<U) ∧ (award E b=loss E b ↔ E=L ∨ E=U) ∧
        (loss E b<award E b ↔ E<L ∨ U<E) := by
  intro T L U award loss
  have first E (low : E≤3 * a) : level a b E=E / 3 := by simp [level, low]
  have middle E (lo : 3 * a<E) (hi : E≤a + 2 * b) : level a b E=(E - a) / 2 := by
    simp [level, not_le.mpr lo, hi]
  have last E (hi : a + 2 * b<E) : level a b E=E - a - b := by
    simp [level, show ¬E≤3 * a by linarith, not_le.mpr hi]
  have eq E (hi : E≤T) : award E a + award E b + award E c=E := by
    dsimp [award]; dsimp [T] at hi
    by_cases u : E≤3 * a
    · rw [first _ u, min_eq_right (by linarith : E / 3≤a), min_eq_right (by linarith : E / 3≤b),
        min_eq_right (by linarith : E / 3≤c)]; ring
    · by_cases v : E≤a + 2 * b
      · rw [middle _ (lt_of_not_ge u) v, min_eq_left (by linarith : a≤(E - a) / 2),
          min_eq_right (by linarith : (E - a) / 2≤b),
          min_eq_right (by linarith : (E - a) / 2≤c)]; ring
      · rw [last _ (lt_of_not_ge v), min_eq_left (by linarith : a≤E - a - b),
          min_eq_left (by linarith : b≤E - a - b),
          min_eq_right (by linarith : E - a - b≤c)]; ring
  have read E : award E b=(if E≤3 * a then E / 3 else if E≤a + 2 * b then (E - a) / 2 else b) := by
    dsimp [award]; unfold level; split_ifs <;>
      first | apply min_eq_left; linarith | apply min_eq_right; linarith
  refine ⟨by dsimp [L]; linarith, by dsimp [U, T, L]; linarith, by dsimp [U, T, L]; linarith, ?_⟩
  intro E h; refine ⟨eq E h.2.le, ?_, ?_⟩
  · have allocation := eq (T - E) (by linarith [h.1]); dsimp [loss]; dsimp [T] at allocation ⊢
    linarith only [allocation]
  · dsimp only [loss]; rw [read E, read (T - E)]; dsimp [L, U, T] at h ⊢
    split_ifs <;> constructor <;> constructor <;> grind

end MathlibExt.GameTheory.MiddleCreditorRuleReversal
