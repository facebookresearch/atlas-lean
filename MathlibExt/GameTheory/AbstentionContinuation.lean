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
loss to lower-bound prediction performance, and §18.1, inequalities (18.1)–(18.2), p. 313,
bound the expected mistakes by a one-step mistake cost plus a continuation term for each
outcome. The abstention action does not appear in the source and is defined here. -/
def risk (B g c x z : ℝ) := max (B + g + 1 - x - z + c * z) (B + x + c * z)

/-- **Minimax value of prediction with an abstention option.** For real baseline $B$,
continuation gap $g≥0$ and nonnegative abstention cost $c$, the optimal worst cost is
$B+g+\min(c,1/2)\max(0,1-g)$.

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

/-- **Exact value of offering abstention.** For real baseline $B$, continuation gap $g≥0$ and
nonnegative abstention cost $c$, the least worst cost without abstention (weight $z=0$) is
$B+g+\frac12\max(0,1-g)$, and with abstention it is $B+g+\min(c,1/2)\max(0,1-g)$. The first
exceeds the second by $\max(0,1/2-c)\max(0,1-g)$, which is strictly positive exactly when
$c<1/2$ and $g<1$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Proposition 18.1.3, p. 313, exploits a fair binary
outcome. The two-parameter value of adding abstention and its strictness test are proved here. -/
theorem option_gain (B g c : ℝ) (hg : 0 ≤ g) (hc : 0 ≤ c) :
    let r := max 0 (1 - g)
    let V₀ := B + g + (1 / 2 : ℝ) * r
    let V := B + g + min c (1 / 2 : ℝ) * r
    IsLeast {v : ℝ | ∃ x, 0 ≤ x ∧ x ≤ 1 ∧ risk B g c x 0 = v} V₀ ∧
      IsLeast {v : ℝ | ∃ x z, 0 ≤ x ∧ 0 ≤ z ∧ x + z ≤ 1 ∧ risk B g c x z = v} V ∧
      V₀ - V = max 0 (1 / 2 - c) * r ∧ (0 < V₀ - V ↔ c < 1 / 2 ∧ g < 1) := by
  intro r V₀ V
  have gap : V₀ - V = max 0 (1 / 2 - c) * r := by
    dsimp only [V₀, V]
    rcases le_total c (1 / 2 : ℝ) with h | h
    · rw [min_eq_left h, max_eq_right (sub_nonneg.mpr h)]; ring
    · rw [min_eq_right h, max_eq_left (sub_nonpos.mpr h)]; ring
  refine ⟨⟨?_, ?_⟩, value B g c hg hc, gap, ?_⟩
  · by_cases large : 1 ≤ g
    · refine ⟨1, by norm_num, le_rfl, ?_⟩
      dsimp only [risk, V₀, r]
      rw [max_eq_left (show (1 : ℝ) - g ≤ 0 by linarith),
        max_eq_left (show B + 1 + c * 0 ≤ B + g + 1 - 1 - 0 + c * 0 by linarith)]
      ring
    · refine ⟨(1 + g) / 2, by linarith, by linarith, ?_⟩
      dsimp only [risk, V₀, r]
      rw [max_eq_right (show (0 : ℝ) ≤ 1 - g by linarith),
        max_eq_left (show B + (1 + g) / 2 + c * 0 ≤ B + g + 1 - (1 + g) / 2 - 0 + c * 0 by
          linarith)]
      ring
  · rintro _ ⟨x, xn, x1, rfl⟩
    have a := le_max_left (B + g + 1 - x - 0 + c * 0) (B + x + c * 0)
    have b := le_max_right (B + g + 1 - x - 0 + c * 0) (B + x + c * 0)
    change _ ≤ risk B g c x 0 at a b
    dsimp only [V₀, r]
    rcases le_total g 1 with h | h
    · rw [max_eq_right (by linarith)]; linarith
    · rw [max_eq_left (by linarith)]; linarith
  · rw [gap, mul_pos_iff]; dsimp only [r]; simp [lt_max_iff, max_lt_iff]

end MathlibExt.GameTheory.AbstentionContinuation
