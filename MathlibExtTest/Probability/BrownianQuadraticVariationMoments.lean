/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BrownianQuadraticVariationMoments
public import MathlibExt.Probability.OrnsteinUhlenbeck

/-!
# Tests for the exact moments of the quadratic variation of Brownian motion

* The variance of the square of a standard Gaussian, `Var_{N(0, 1)}[x²] = 2`, and the second moment
  `T` of the one-cell increment `B T - B 0`.
* With `T = 1` and `n = 2`: each increment has law `N(0, 1/2)`, and the quadratic sum has mean `1`,
  variance `1`, mean square deviation `1` from `1` and `L²` distance `1` to `1`.
* With `n = 1` the quadratic sum is `(B T - B 0)²`, of variance `2 T²`.
* A non-vacuity witness: the coordinate process of the Kolmogorov-extension Brownian measure on
  paths satisfies every clause of `IsPreBrownianReal.moments_sum_sq_increment_uniformMesh`.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal

namespace MathlibExtTest.Probability.BrownianQuadraticVariationMoments

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- With one cell, the increment `B T - B 0` has second moment `T`. -/
example (hB : IsPreBrownianReal B P) (T : ℝ≥0) :
    ∫ ω, (B (T * (0 + 1) / 1) ω - B (T * 0 / 1) ω) ^ 2 ∂P = T := by
  simpa using hB.integral_sq_increment_uniformMesh T 1 0

/-- The square of a standard Gaussian has variance `2`. -/
example : Var[fun x : ℝ ↦ x ^ 2; gaussianReal 0 1] = 2 := by
  simpa using variance_fun_sq_gaussianReal 1

/-- With `T = 1` and `n = 2`, each increment has law `N(0, 1/2)`. -/
example (hB : IsPreBrownianReal B P) (k : ℕ) :
    HasLaw (fun ω ↦ B (1 * (k + 1) / 2) ω - B (1 * k / 2) ω) (gaussianReal 0 (1 / 2)) P := by
  simpa using hB.hasLaw_increment_uniformMesh 1 2 k

/-- With `T = 1` and `n = 2`, the quadratic sum has mean `1`. -/
example (hB : IsPreBrownianReal B P) :
    ∫ ω, ∑ k ∈ range 2, (B (1 * (k + 1) / 2) ω - B (1 * k / 2) ω) ^ 2 ∂P = 1 := by
  simpa using hB.integral_sum_sq_increment_uniformMesh 1 (n := 2) two_ne_zero

/-- With `T = 1` and `n = 2`, the quadratic sum has variance `2 · 1² / 2 = 1`. -/
example (hB : IsPreBrownianReal B P) :
    Var[fun ω ↦ ∑ k ∈ range 2, (B (1 * (k + 1) / 2) ω - B (1 * k / 2) ω) ^ 2; P] = 1 := by
  have h := hB.variance_sum_sq_increment_uniformMesh 1 2
  norm_num at h ⊢
  exact h

/-- With `T = 1` and `n = 2`, the mean square deviation of the quadratic sum from `1` is `1`. -/
example (hB : IsPreBrownianReal B P) :
    ∫ ω, (∑ k ∈ range 2, (B (1 * (k + 1) / 2) ω - B (1 * k / 2) ω) ^ 2 - 1) ^ 2 ∂P = 1 := by
  have h := hB.integral_sum_sq_increment_uniformMesh_sub_sq 1 (n := 2) two_ne_zero
  norm_num at h ⊢
  exact h

/-- With `T = 1` and `n = 2`, the `L²` distance of the quadratic sum to `1` is `√(2/2) · 1 = 1`. -/
example (hB : IsPreBrownianReal B P) :
    eLpNorm (fun ω ↦ ∑ k ∈ range 2, (B (1 * (k + 1) / 2) ω - B (1 * k / 2) ω) ^ 2 - 1) 2 P =
      1 := by
  have h := hB.eLpNorm_sum_sq_increment_uniformMesh_sub 1 (n := 2) two_ne_zero
  norm_num at h ⊢
  exact h

/-- With one cell the quadratic sum `(B T - B 0)²` has variance `2 T²`. -/
example (hB : IsPreBrownianReal B P) (T : ℝ≥0) :
    Var[fun ω ↦ ∑ k ∈ range 1, (B (T * (k + 1) / 1) ω - B (T * k / 1) ω) ^ 2; P] =
      2 * (T : ℝ) ^ 2 := by
  simpa using hB.variance_sum_sq_increment_uniformMesh T 1

/-- Non-vacuity: a pre-Brownian motion exists, and its quadratic sums along the uniform mesh of
`[0, T]` into `n ≥ 1` cells satisfy every clause of the theorem. -/
example (T : ℝ≥0) {n : ℕ} (hn : n ≠ 0) : ∃ μ : Measure (ℝ≥0 → ℝ),
    ∫ f, ∑ k ∈ range n, (f (T * (k + 1) / n) - f (T * k / n)) ^ 2 ∂μ = T ∧
      Var[fun f : ℝ≥0 → ℝ ↦ ∑ k ∈ range n, (f (T * (k + 1) / n) - f (T * k / n)) ^ 2; μ] =
        2 * (T : ℝ) ^ 2 / n ∧
      eLpNorm (fun f : ℝ≥0 → ℝ ↦ ∑ k ∈ range n, (f (T * (k + 1) / n) - f (T * k / n)) ^ 2 - T)
        2 μ = ENNReal.ofReal (√(2 / n) * T) := by
  obtain ⟨μ, hμ⟩ := exists_isPreBrownianReal_eval
  obtain ⟨-, -, -, -, h1, h2, -, h3⟩ := hμ.moments_sum_sq_increment_uniformMesh T hn
  exact ⟨μ, h1, h2, h3⟩

end MathlibExtTest.Probability.BrownianQuadraticVariationMoments
