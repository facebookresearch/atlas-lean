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

open MeasureTheory Filter Topology MathlibExt.Probability.Statistics.DensityProjection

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

/-- The Kullback–Leibler distance of a density from itself is `0`, whatever the density
(including points where it vanishes), for every reference measure. -/
example (μ : Measure ℝ) (p : ℝ → ℝ) : discrepancyDistance μ klDiscrepancy p p = 0 := by
  unfold discrepancyDistance
  have : ∀ y, klDiscrepancy (p y) (p y) * p y = 0 := by
    intro y
    by_cases h : p y = 0
    · simp [h]
    · simp [klDiscrepancy, div_self h]
  simp [this]

/-- The squared `L²` distance of a density from itself is `0`. -/
example (μ : Measure ℝ) (p : ℝ → ℝ) : discrepancyDistance μ squaredL2Discrepancy p p = 0 := by
  unfold discrepancyDistance
  have : ∀ y, squaredL2Discrepancy (p y) (p y) * p y = 0 := by
    intro y; simp [squaredL2Discrepancy]
  simp [this]

/-- A member that vanishes identically is not admissible: its distance by the formula is `0`, which
is why `projectionSet` ranges over an explicit set `Θ` and `admissibleParameters` excludes it. -/
example (μ : Measure ℝ) [NeZero μ] (p : ℝ → ℝ) :
    discrepancyDistance μ squaredL2Discrepancy p (fun _ => 0) = 0 ∧
      (0 : Fin 1 → ℝ) ∉
        admissibleParameters μ squaredL2Discrepancy p (fun (_ : Fin 1 → ℝ) _ => 0) := by
  refine ⟨by simp [discrepancyDistance, squaredL2Discrepancy], fun h => ?_⟩
  have := h.2
  simp only [ne_eq, not_true_eq_false, Filter.eventually_false_iff_eq_bot] at this
  exact NeZero.ne _ (Measure.measure_univ_eq_zero.1 (by simpa [ae_eq_bot] using this))

/-- With no parameters (`k = 0`) every `β` is a minimizer over `Θ = univ`, and the projection
parameter is the unique element. -/
example (μ : Measure ℝ) (f : ℝ → ℝ → ℝ) (p : ℝ → ℝ) (g : (Fin 0 → ℝ) → ℝ → ℝ) :
    projectionParameter μ Set.univ f p g ∈ projectionSet μ Set.univ f p g := by
  refine projectionParameter_mem ⟨fun _ => 0, ⟨Set.mem_univ _, ?_⟩, ?_⟩
  · intro β _
    rw [Subsingleton.elim β (fun _ => 0)]
  · intro β hβ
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

/-! ### Inhabiting the hypotheses of Example 1a (moment matching)

The reference measure is the uniform law on `[0, 1]`, the model has one parameter and a basis
function `b = 0`, so that every member is the uniform density; the target is the uniform density.
Every hypothesis of `expFamily_moment_matching` is discharged: the family is normalized for every
`β` (which fails for Lebesgue measure on `ℝ` at `β = 0`), the minimizer `β₀ = 0` lies in the
interior of `Θ = univ`, and differentiation under the integral sign is justified. -/

/-- The uniform law on `[0, 1]`. -/
noncomputable abbrev unif : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)

instance : IsProbabilityMeasure unif := ⟨by simp [Measure.restrict_apply]⟩

/-- The basis function `b = 0`. -/
def zeroBasis : Fin 1 → ℝ → ℝ := fun _ _ => 0

/-- The target density: the uniform density on `[0, 1]`. -/
noncomputable def uniformDensity : ℝ → ℝ := (Set.Icc (0 : ℝ) 1).indicator fun _ => (1 : ℝ)

lemma logPartition_zeroBasis (β : Fin 1 → ℝ) : expFamilyLogPartition unif zeroBasis β = 0 := by
  simp [expFamilyLogPartition, zeroBasis]

lemma expFamily_zeroBasis : expFamily unif zeroBasis = fun _ _ => 1 := by
  funext β y
  simp [expFamily, zeroBasis, logPartition_zeroBasis]

lemma klDiscrepancy_uniformDensity (y : ℝ) : klDiscrepancy (uniformDensity y) 1 = 0 := by
  by_cases h : y ∈ Set.Icc (0 : ℝ) 1 <;> simp [klDiscrepancy, uniformDensity, h]

example (j : Fin 1) :
    ∫ y, zeroBasis j y * expFamily unif zeroBasis 0 y ∂unif =
      ∫ y, zeroBasis j y * uniformDensity y ∂unif := by
  refine expFamily_moment_matching unif Set.univ zeroBasis uniformDensity
    (s := Set.univ) (β₀ := 0) Filter.univ_mem Filter.univ_mem ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ j
  · intro β _
    rw [show expFamilyLogPartition unif zeroBasis = fun _ => 0 from funext logPartition_zeroBasis]
    exact differentiableAt_const _
  · intro β _
    simp [zeroBasis]
  · rw [expFamily_zeroBasis]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact Filter.Eventually.of_forall fun y β _ => by simp
    · exact ⟨fun _ => 0, integrable_zero _ _ _, Filter.Eventually.of_forall fun y β _ => by simp⟩
    · exact Filter.Eventually.of_forall fun β => aestronglyMeasurable_const
    · exact integrable_const 1
    · simpa using aestronglyMeasurable_const
  · rw [expFamily_zeroBasis]
    refine ⟨⟨fun _ => 0, integrable_zero _ _ _, Filter.Eventually.of_forall fun y β _ => by simp⟩,
      Filter.Eventually.of_forall fun β => ?_, ?_⟩
    · simp [klDiscrepancy_uniformDensity]
    · have h0 : fderiv ℝ (fun _ : Fin 1 → ℝ => (1 : ℝ)) 0 = 0 := by simp
      simp only [momentBracket, h0, smul_zero]
      exact aestronglyMeasurable_const
  · refine ⟨Set.mem_univ _, fun β _ => ?_⟩
    rw [expFamily_zeroBasis]
  · exact (integrable_const (1 : ℝ)).indicator measurableSet_Icc
  · simp [uniformDensity]
  · intro j; simp [zeroBasis]

end MathlibExtTest.Probability.Statistics.DensityProjection
