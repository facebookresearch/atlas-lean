/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.DensityProjection

@[expose] public section

namespace MathlibExtTest.Probability.Statistics.DensityProjection

open MeasureTheory MathlibExt.Probability.Statistics.DensityProjection

/-- Concrete test: for `p = 1`, `q = 2` the squared `L²` discrepancy function is `1 / 2`, its
derivative in `q` is `3 / 4` (`(-2 (p - q) q - (p - q)²) / q² = (4 - 1) / 4`), and the bracket
`f + q f₂'` is `2 (q - p) = 2`. -/
example : squaredL2Discrepancy 1 2 = 1 / 2 ∧ squaredL2Deriv 1 2 = 3 / 4 ∧
    squaredL2Discrepancy 1 2 + 2 * squaredL2Deriv 1 2 = 2 * (2 - 1) := by
  unfold squaredL2Discrepancy squaredL2Deriv
  norm_num

/-- Concrete test: the squared `L²` discrepancy function at `p = 3`, `q = 1` is
`(3 - 1)² / 1 = 4`, and its derivative in `q` there is
`(-2 (3 - 1) * 1 - (3 - 1)²) / 1 = -8`, which `hasDerivAt_squaredL2Discrepancy` confirms. -/
example : squaredL2Discrepancy 3 1 = 4 ∧ squaredL2Deriv 3 1 = -8 ∧
    HasDerivAt (squaredL2Discrepancy 3) (-8) 1 := by
  refine ⟨by norm_num [squaredL2Discrepancy], by norm_num [squaredL2Deriv], ?_⟩
  have := hasDerivAt_squaredL2Discrepancy (p := 3) (q := 1) one_ne_zero
  convert this using 1
  norm_num [squaredL2Deriv]

/-- Concrete test: Kullback–Leibler at `p = q = 2`: `f = 0`, `∂f/∂q = -1 / 2`, bracket
`f + q f₂' = -1 = -p / q`. -/
example : klDiscrepancy 2 2 = 0 ∧ klDeriv 2 2 = -1 / 2 ∧
    klDiscrepancy 2 2 + 2 * klDeriv 2 2 = -(2 / 2) := by
  unfold klDiscrepancy klDeriv
  norm_num

/-- Concrete test: for the Kullback–Leibler discrepancy function at `p = 0` (where the paper's
`(p/q) log (p/q)` is `0`) the derivative formula and the bracket are `0`, consistent with
`-p / q = 0`. -/
example (q : ℝ) (hq : q ≠ 0) :
    klDeriv 0 q = 0 ∧ klDiscrepancy 0 q + q * klDeriv 0 q = -(0 / q) := by
  refine ⟨by simp [klDeriv], kl_bracket hq⟩

/-- The Kullback–Leibler divergence of a density from itself is `0`, whatever the density
(including points where it vanishes). -/
example (p : ℝ → ℝ) : discrepancyDistance klDiscrepancy p p = 0 := by
  unfold discrepancyDistance
  have : ∀ y, klDiscrepancy (p y) (p y) * p y = 0 := by
    intro y
    by_cases h : p y = 0
    · simp [h]
    · simp [klDiscrepancy, div_self h]
  simp [this]

/-- The squared `L²` discrepancy of a density from itself is `0`. -/
example (p : ℝ → ℝ) : discrepancyDistance squaredL2Discrepancy p p = 0 := by
  unfold discrepancyDistance
  have : ∀ y, squaredL2Discrepancy (p y) (p y) * p y = 0 := by
    intro y; simp [squaredL2Discrepancy]
  simp [this]

/-- With no parameters (`k = 0`) every `β` is a minimizer, and the projection parameter is the
unique element. -/
example (f : ℝ → ℝ → ℝ) (p : ℝ → ℝ) (g : (Fin 0 → ℝ) → ℝ → ℝ) :
    projectionParameter f p g ∈ projectionSet f p g := by
  refine projectionParameter_mem ⟨fun _ => 0, ?_, ?_⟩
  · intro β
    rw [Subsingleton.elim β (fun _ => 0)]
  · intro β _
    exact Subsingleton.elim _ _

/-- The truncated series with one basis function `b(y) = y` has parameter-gradient `y`. -/
example (q : ℝ → ℝ) (β : Fin 1 → ℝ) (y : ℝ) :
    modelGradient (truncatedSeries q (fun _ y => y)) β 0 y = y :=
  modelGradient_truncatedSeries q (fun _ y => y) β 0 y

/-- The truncated series evaluates as `q(y) + ∑ βⱼ bⱼ(y)`: with `q = 1`, `b₀(y) = y`,
`b₁(y) = y²`, `β = (2, 3)` and `y = 2`: `1 + 4 + 12 = 17`. -/
example : truncatedSeries (fun _ => (1 : ℝ)) (![fun y => y, fun y => y ^ 2]) ![2, 3] 2 = 17 := by
  simp [truncatedSeries, Fin.sum_univ_two]
  norm_num

/-- The exponential family is positive and integrates to one when `exp{βᵀ b}` is integrable. -/
example {k : ℕ} (b : Fin k → ℝ → ℝ) (β : Fin k → ℝ)
    (hZ : Integrable fun y => Real.exp (∑ j, β j * b j y)) :
    0 < expFamily b β 0 ∧ ∫ y, expFamily b β y = 1 :=
  ⟨expFamily_pos b β 0, integral_expFamily b β hZ⟩

end MathlibExtTest.Probability.Statistics.DensityProjection
