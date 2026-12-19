/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! # Binary quadratic market updates under a hard loss limit -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.QuadraticUpdateBudget

/-- **Outcome-dependent profit from revising a forecast.** A trader changes the posted
probability of one from $p$ to $q$ and receives the new quadratic score minus the old
score after the outcome $y∈\{0,1\}$ is revealed. Use the score $-(q-y)^2$; an additive
constant depending only on the outcome does not affect the trader's profit. A hard budget
$B$ limits the possible loss separately in each outcome.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §16.3.2, p. 294, gives the binary quadratic
score in the text following Remark 16.3.2. The update contract is defined here. -/
def gain (p q : ℝ) (y : Bool) :=
  if y then (1 - p) ^ 2 - (1 - q) ^ 2 else p ^ 2 - q ^ 2

/-- **Feasible updates and the unique best report.** Let $p$ be the initial probability,
$r$ the trader's belief, and $B≥0$ the maximum loss in either outcome. The feasible reports
form the interval with lower end $L=\max(0,1-\sqrt{(1-p)^2+B})$ and upper end
$H=\min(1,\sqrt{p^2+B})$. It contains $p$. The unique feasible report maximizing expected
profit is the projection of $r$ onto this interval. Moving all the way to $r$ requires
budget at least the larger of $r^2-p^2$ and $(1-r)^2-(1-p)^2$. At $B=0$ no nontrivial
update is possible; the rule also covers endpoint beliefs.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §16.3.2, p. 294, treats truthful quadratic
scores. The feasible update interval and optimal budgeted report are proved here. -/
theorem best (p r B : ℝ) (hp : p ∈ Set.Icc 0 1) (hr : r ∈ Set.Icc 0 1) (nb : 0 ≤ B) :
    let fit := fun q : ℝ => q ∈ Set.Icc 0 1 ∧ ∀ y, -B ≤ gain p q y
    let L := max 0 (1 - Real.sqrt ((1 - p) ^ 2 + B)); let H := min 1 (Real.sqrt (p ^ 2 + B))
    let z := max L (min H r); let E := fun q => r * gain p q true + (1 - r) * gain p q false
    (∀ q, fit q ↔ q ∈ Set.Icc L H) ∧ p ∈ Set.Icc L H ∧ fit z ∧
      (fit r ↔ max (r ^ 2 - p ^ 2) ((1 - r) ^ 2 - (1 - p) ^ 2) ≤ B) ∧
      ∀ q, fit q → E q + (q - z) ^ 2 ≤ E z ∧ (E q=E z ↔ q=z) := by
  intro fit L H z E
  have condition (q) : fit q ↔
      q ∈ Set.Icc 0 1 ∧ q ^ 2 ≤ p ^ 2 + B ∧ (1 - q) ^ 2 ≤ (1 - p) ^ 2 + B := by
    constructor
    · rintro ⟨box, ok⟩; have a := ok false; have b := ok true
      norm_num [gain] at a b
      exact ⟨box, by linarith, by linarith⟩
    · rintro ⟨box, a, b⟩; refine ⟨box, ?_⟩; intro y; cases y <;> dsimp [gain] <;> linarith
  have interval (q) : fit q ↔ q ∈ Set.Icc L H := by
    rw [condition]; simp only [L, H, Set.mem_Icc, max_le_iff, le_min_iff]; constructor
    · rintro ⟨⟨lo, hi⟩, a, b⟩; have q₁ := Real.le_sqrt_of_sq_le a
      have q₂ := Real.le_sqrt_of_sq_le b
      exact ⟨⟨lo, by linarith⟩, hi, q₁⟩
    · rintro ⟨⟨lo, l⟩, hi, u⟩; exact ⟨⟨lo, hi⟩, (Real.le_sqrt lo (by positivity)).1 u,
        (Real.le_sqrt (sub_nonneg.mpr hi) (by positivity)).1 (by linarith)⟩
  have mem := (interval p).1 ((condition p).2 ⟨hp, by linarith, by linarith⟩)
  have ord := mem.1.trans mem.2
  have zmem : z ∈ Set.Icc L H := ⟨le_max_left .., max_le ord (min_le_left ..)⟩
  have profit (q) : E q=(r - p) ^ 2 - (r - q) ^ 2 := by dsimp [E, gain]; ring
  refine ⟨interval, mem, (interval _).2 zmem, ?_, ?_⟩
  · rw [condition, max_le_iff]; constructor
    · rintro ⟨_, a, b⟩; exact ⟨by linarith, by linarith⟩
    · rintro ⟨a, b⟩; exact ⟨hr, by linarith, by linarith⟩
  · intro q h; obtain ⟨ql, qh⟩ := (interval q).1 h
    have side : 0 ≤ (r - z) * (z - q) := by
      dsimp [z]; rcases le_total r L with a|a
      · rw [min_eq_right (a.trans ord), max_eq_left a]; exact mul_nonneg_of_nonpos_of_nonpos
          (sub_nonpos.mpr a) (sub_nonpos.mpr ql)
      · rcases le_total r H with b|b
        · rw [min_eq_right b, max_eq_right a]; simp
        · rw [min_eq_left b, max_eq_right ord]
          exact mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr qh)
    have gap : E q + (q - z) ^ 2 ≤ E z := by rw [profit, profit]; nlinarith
    exact ⟨gap,⟨fun eq => by nlinarith [sq_nonneg (q - z)], fun eq => by rw [eq]⟩⟩

end MathlibExt.GameTheory.QuadraticUpdateBudget
