/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Binary prediction with abstention and continuation costs -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.AbstentionContinuation

/-- **Worst one-step cost of a prediction mixture.** The two continuations cost $B+g$ and
$B$ respectively, with $g≥0$ (relabel the outcomes if needed). A correct guess costs zero,
a mistake one, and abstaining costs $c≥0$ independently of the outcome. Put weight $x$ on
guessing the larger-cost outcome and $z$ on abstention; the other guess has weight $1-x-z$.
The outcome is picked without observing the sampled action. The expression is the worse
of the two expected costs, not an expectation over a prior for the outcome.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Proposition 18.1.3, p. 313, uses binary mistake
loss to lower-bound prediction performance. Abstention and continuation costs are defined here. -/
def risk (B g c x z : ℝ) := max (B + g + 1 - x - z + c * z) (B + x + c * z)

/-- **Minimax value of prediction with an abstention option.** For real baseline $B$,
continuation gap $g≥0$ and nonnegative abstention cost $c$, the optimal worst cost is
$B+g+\min(c,1/2)\max(0,1-g)$. If $g≥1$ always guess the larger-continuation outcome.
For $g<1$, use abstention probability $1-g$ when $c≤1/2$, guessing that outcome otherwise;
when $c≥1/2$, a mixture of just the guesses attains the same minimax formula. Boundary ties
are allowed.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Proposition 18.1.3, p. 313, treats a binary
perfect-expert setting. The minimax formula for this three-action stage game is proved here. -/
theorem value (B g c : ℝ) (hg : 0 ≤ g) (hc : 0 ≤ c) :
    let t := min c (1 / 2 : ℝ); let V := B + g + t * max 0 (1 - g)
    IsLeast {v : ℝ | ∃ x z, 0 ≤ x ∧ 0 ≤ z ∧ x + z ≤ 1 ∧ risk B g c x z=v} V := by
  intro t V
  constructor
  · by_cases large : 1 ≤ g
    · refine ⟨1, 0, by norm_num, le_rfl, by norm_num, ?_⟩
      dsimp [risk, V]; rw [max_eq_left (sub_nonpos.mpr large)]
      simp only [mul_zero, add_zero, sub_zero]
      rw [max_eq_left (by linarith)]; ring
    · have gg : 0 ≤ 1 - g := by linarith
      by_cases cheap : c ≤ 1 / 2
      · refine ⟨g, 1 - g, hg, gg, by linarith, ?_⟩
        dsimp [risk, V, t]; rw [max_eq_right gg, min_eq_left cheap]
        simp only [max_def]; split_ifs <;> ring
      · refine ⟨(1 + g) / 2, 0, by linarith, le_rfl, by linarith, ?_⟩
        dsimp [risk, V, t]; rw [max_eq_right gg, min_eq_right (le_of_not_ge cheap)]
        simp only [max_def]; split_ifs <;> ring
  · rintro _ ⟨x, z, xn, zn, prob, rfl⟩
    have a := le_max_left (B + g + 1 - x - z + c * z) (B + x + c * z)
    have b := le_max_right (B + g + 1 - x - z + c * z) (B + x + c * z)
    change _ ≤ risk B g c x z at a b
    by_cases large : 1 ≤ g
    · dsimp [V]; rw [max_eq_left (sub_nonpos.mpr large), mul_zero, add_zero]
      nlinarith [mul_nonneg hc zn]
    · have tn : 0 ≤ t := le_min hc (by norm_num)
      have th : t ≤ 1 / 2 := min_le_right ..
      have tc : t ≤ c := min_le_left ..
      dsimp only [V]; rw [max_eq_right (by linarith)]
      have m1 := mul_nonneg (show 0 ≤ 1 - 2 * t by linarith) (show 0 ≤ 1 - x - z by linarith)
      have m2 := mul_nonneg (sub_nonneg.mpr tc) zn
      nlinarith only [mul_le_mul_of_nonneg_left a (show 0 ≤ 1 - t by linarith),
        mul_le_mul_of_nonneg_left b tn, m1, m2]

/-- **Exact value of offering abstention.** Compare the optimal values with abstention fee
$c≥0$ and fee $1/2$, at which a fair random guess duplicates abstention's loss for either
outcome. The saving is $(1/2-c)_+(1-g)_+$, with $g$ the nonnegative continuation gap.
It is strictly positive exactly when the fee is below one half and the gap below one.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Proposition 18.1.3, p. 313, exploits a fair binary
outcome. The two-parameter value of adding abstention and its strictness test are proved here. -/
theorem option_gain (g c : ℝ) : let r := max 0 (1 - g)
    (1 / 2 : ℝ) * r - min c (1 / 2) * r = max 0 (1 / 2 - c) * r ∧
      (0 < max 0 (1 / 2 - c) * r ↔ c < 1 / 2 ∧ g < 1) := by
  intro r; constructor
  · rcases le_total c (1 / 2 : ℝ) with h | h
    · rw [min_eq_left h, max_eq_right (sub_nonneg.mpr h)]; ring
    · rw [min_eq_right h, max_eq_left (sub_nonpos.mpr h)]; ring
  · dsimp [r]; rw [mul_pos_iff]; simp [lt_max_iff, max_lt_iff]

end MathlibExt.GameTheory.AbstentionContinuation
