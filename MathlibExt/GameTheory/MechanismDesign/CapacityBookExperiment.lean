/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Interior demand probes for a portfolio of capped concessions -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.CapacityBookExperiment

/-- **Optimized receipt index for a portfolio of four saturation levels.** At a
nonnegative demand intercept $x$, a linear market with saturation point $t$ returns
$x^2-\max(0,x-t)^2$ in normalized money units. This is its optimized revenue,
with common scale factors absorbed into the nonnegative portfolio weights. Sum
over saturation points one, two, three and four. The response formula, not an
unobserved seller strategy, is the input to the disclosure experiment.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares attainable
payoffs. The capped-market response and its observation scheme are specified here. -/
def book (a b c d x : ℝ) :=
  let r := fun t => x ^ 2 - (max 0 (x - t)) ^ 2
  a * r 1 + b * r 2 + c * r 3 + d * r 4

/-- **The central demand probe most sharply separates four hidden capacity weights.**
Compare portfolios on the same four saturation levels. Equal optimized receipts at
demand intercepts one, four and five are equivalent to equal receipts throughout
$[0,1]$ and $[4,\infty)$. They leave exactly one direction invisible: the differences
in weights are $(-s,3s,-3s,s)$ for a unique $s$, restricted only by nonnegativity
when portfolios must have positive holdings or zero holdings. At the interior point
$5/2$ the revenue difference is $3s/2$. For unequal compatible portfolios this is
the unique nonnegative probe maximizing the absolute discrepancy, so a single
additional observation there identifies the full book. The algebraic comparisons
also hold for signed weights; no normalization of total holdings is assumed.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, concerns payoff
comparisons. The hidden direction and its sharp identifying probe are derived here. -/
theorem midpoint (a b c d A B C D : ℝ) :
    let G := fun x => book a b c d x - book A B C D x; let s := d - D
    let outside := ∀ x : ℝ, 0≤x → (x≤1 ∨ 4≤x) → G x=0
    (G 1=0 ∧ G 4=0 ∧ G 5=0 ↔ outside) ∧
      (outside ↔ a - A= -s ∧ b - B=3 * s ∧ c - C= -3 * s) ∧
      (outside → G (5 / 2)=3 * s / 2 ∧ (s≠0 → ∀ x≥0,
        |G x|≤|G (5 / 2)| ∧ (|G x|=|G (5 / 2)| ↔ x=5 / 2))) := by
  intro G s outside
  let R := fun x t : ℝ => x ^ 2 - (max 0 (x - t)) ^ 2
  let F := fun x : ℝ => -R x 1 + 3 * R x 2 - 3 * R x 3 + R x 4
  have low x t (h : x≤t) : R x t=x ^ 2 := by dsimp [R]; rw [max_eq_left (sub_nonpos.mpr h)]; ring
  have high x t (h : t≤x) : R x t=2 * x * t - t ^ 2 := by
    dsimp [R]; rw [max_eq_right (sub_nonneg.mpr h)]; ring
  have l x (h : x≤1) : F x=0 := by
    dsimp only [F]
    rw [low _ _ h, low _ _ (by linarith), low _ _ (by linarith), low _ _ (by linarith)]; ring
  have u x (h : 4≤x) : F x=0 := by
    dsimp only [F]
    rw [high _ _ (by linarith), high _ _ (by linarith), high _ _ (by linarith), high _ _ h]; ring
  let fit := a - A= -s ∧ b - B=3 * s ∧ c - C= -3 * s
  have pin (eq : G 1=0 ∧ G 4=0 ∧ G 5=0) : fit := by
    obtain ⟨l, m, r⟩ := eq; norm_num [G, book] at l m r; dsimp [fit, s]
    exact ⟨by linarith, by linarith, by linarith⟩
  have form (h : fit) x : G x=s * F x := by
    obtain ⟨h1, h2, h3⟩ := h; have h4 : d - D=s := rfl
    change _=s * (-R x 1 + 3 * R x 2 - 3 * R x 3 + R x 4)
    change a * R x 1 + b * R x 2 + c * R x 3 + d * R x 4-
      (A * R x 1 + B * R x 2 + C * R x 3 + D * R x 4)=_
    linear_combination R x 1 * h1 + R x 2 * h2 + R x 3 * h3 + R x 4 * h4
  have samples (h : outside) : G 1=0 ∧ G 4=0 ∧ G 5=0 :=
    ⟨h 1 (by norm_num) (Or.inl le_rfl), h 4 (by norm_num) (Or.inr le_rfl),
      h 5 (by norm_num) (Or.inr (by norm_num))⟩
  have unseen (h : fit) : outside := by
    rintro x _ (lo|hi); exacts [by rw [form h, l x lo, mul_zero], by rw [form h, u x hi, mul_zero]]
  have mid x (lo : 2≤x) (hi : x≤3) : F x=3 / 2 - 2 * (x - 5 / 2) ^ 2 := by
    dsimp only [F]
    rw [high _ 1 (by linarith), high _ 2 lo, low _ 3 hi, low _ 4 (by linarith)]; ring
  have peak : F (5 / 2)=3 / 2 := by rw [mid _ (by norm_num) (by norm_num)]; ring
  refine ⟨⟨fun h => unseen (pin h), samples⟩,⟨fun h => pin (samples h), unseen⟩, ?_⟩
  intro out; have law := form (pin (samples out)); refine ⟨by rw [law, peak]; ring, ?_⟩
  intro nz x _; have bounds : 0≤F x ∧ F x≤3 / 2 ∧ (F x=3 / 2 → x=5 / 2) := by
    by_cases lo : x≤1
    · rw [l _ lo]; norm_num
    by_cases hi : 4≤x
    · rw [u _ hi]; norm_num
    by_cases left : x<2
    · have eq : F x=(x - 1) ^ 2 := by
        dsimp only [F]
        rw [high _ 1 (by linarith), low _ 2 left.le, low _ 3 (by linarith),
          low _ 4 (by linarith)]; ring
      have val := pow_le_pow_left₀ (show 0≤x - 1 by linarith) (show x - 1≤1 by linarith) 2
      rw [eq]; exact ⟨sq_nonneg _, by nlinarith only [val], fun h => by nlinarith only [h, val]⟩
    by_cases right : 3<x
    · have eq : F x=(4 - x) ^ 2 := by
        dsimp only [F]
        rw [high _ 1 (by linarith), high _ 2 (by linarith), high _ 3 right.le,
          low _ 4 (by linarith)]; ring
      have val := pow_le_pow_left₀ (show 0≤4 - x by linarith) (show 4 - x≤1 by linarith) 2
      rw [eq]; exact ⟨sq_nonneg _, by nlinarith only [val], fun h => by nlinarith only [h, val]⟩
    rw [mid _ (by linarith) (by linarith)]
    have bound := mul_nonneg (show 0≤x - 2 by linarith) (show 0≤3 - x by linarith)
    exact ⟨by nlinarith only [bound], by nlinarith only [sq_nonneg (x - 5 / 2)],
      fun h => by nlinarith only [h, sq_nonneg (x - 5 / 2)]⟩
  rw [law, law, abs_mul, abs_mul, peak, abs_of_nonneg bounds.1,
    abs_of_pos (by norm_num : (0 : ℝ)<3 / 2)]
  exact ⟨mul_le_mul_of_nonneg_left bounds.2.1 (abs_nonneg _),
    ⟨fun e => bounds.2.2 (mul_left_cancel₀ (abs_ne_zero.mpr nz) e),
      fun e => e ▸ congrArg (fun v => |s| * v) peak⟩⟩

end MathlibExt.GameTheory.CapacityBookExperiment
