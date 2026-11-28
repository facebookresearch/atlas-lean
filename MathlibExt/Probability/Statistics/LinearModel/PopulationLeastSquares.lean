/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.Filter.Extr
public import Mathlib.Probability.Moments.Variance

/-!
# Population least squares with one predictor and an intercept

For square-integrable real random variables `X` and `Y` on a probability space, if `Y` has
positive variance, the expected squared residual has a unique minimizing intercept and slope.
The excess loss splits into the squared mean of the residual and the predictor variance times
the squared error in the slope.

## References

* ATLAS roadmap, *Beta is the least-squares slope*, statement and proof paragraphs. The page
  derives the result directly, without an external source.
* The loss decomposition uses Mathlib's covariance and variance identities and the
  orthogonality of the residual at the optimal slope.
-/

public section

open MeasureTheory ProbabilityTheory

namespace MathlibExt.Probability.Statistics.LinearModel

/-- **Population least-squares slope and intercept.** Let `X` (response) and `Y` (predictor) be
square-integrable real random variables under the probability measure `μ`, with `Var[Y; μ] > 0`.
Among all real pairs `(a, b)` of intercept and slope, the expected squared residual
`∫ ω, (X ω - a - b * Y ω) ^ 2 ∂μ` is minimized exactly at `b = cov[X, Y; μ] / Var[Y; μ]`
and `a = μ[X] - b * μ[Y]`. The residual square is integrable for every pair, and the positive
variance excludes division by zero. See the statement of *Beta is the least-squares slope* in
the ATLAS roadmap. -/
theorem isMinOn_population_least_squares_iff
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : Ω → ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) (hVar : 0 < Var[Y; μ]) (a b : ℝ) :
    IsMinOn (fun p : ℝ × ℝ ↦ ∫ ω, (X ω - p.1 - p.2 * Y ω) ^ 2 ∂μ) Set.univ (a, b) ↔
      b = cov[X, Y; μ] / Var[Y; μ] ∧ a = μ[X] - b * μ[Y] := by
  let β := cov[X, Y; μ] / Var[Y; μ]
  let residual := fun ω ↦ X ω - β * Y ω
  let c := Var[residual; μ]
  have hβY := hY.const_mul β
  have hresidual : MemLp residual 2 μ := hX.sub hβY
  have horth : cov[residual, Y; μ] = 0 := by
    dsimp only [residual]
    rw [covariance_fun_sub_left hX hβY hY, covariance_const_mul_left,
      covariance_self hY.aemeasurable]
    simp only [β, div_mul_cancel₀ _ hVar.ne', sub_self]
  have hloss (a b : ℝ) : (∫ ω, (X ω - a - b * Y ω) ^ 2 ∂μ) =
      c + Var[Y; μ] * (b - β) ^ 2 + (μ[X] - b * μ[Y] - a) ^ 2 := by
    have hbY := hY.const_mul b
    have hres : MemLp (fun ω ↦ X ω - b * Y ω) 2 μ := hX.sub hbY
    have hshift : MemLp (fun ω ↦ X ω - b * Y ω - a) 2 μ := hres.sub (memLp_const a)
    have hmean : μ[fun ω ↦ X ω - b * Y ω - a] = μ[X] - b * μ[Y] - a := by
      rw [integral_sub (hres.integrable one_le_two) (integrable_const a),
        integral_sub (hX.integrable one_le_two) (hbY.integrable one_le_two),
        integral_const_mul, integral_const]
      simp
    have hv : Var[fun ω ↦ X ω - b * Y ω - a; μ] = c + Var[Y; μ] * (b - β) ^ 2 := by
      rw [variance_sub_const hres.aestronglyMeasurable]
      have hdecomp : (fun ω ↦ X ω - b * Y ω) = fun ω ↦ residual ω - (b - β) * Y ω := by
        funext ω
        dsimp only [residual]
        ring
      rw [hdecomp, variance_fun_sub hresidual (hY.const_mul (b - β)),
        covariance_const_mul_right, horth, mul_zero, mul_zero, sub_zero, variance_const_mul,
        mul_comm ((b - β) ^ 2)]
    have h := variance_eq_sub hshift
    simp only [Pi.pow_apply, hmean, hv] at h
    simp only [sub_right_comm (X _) a]
    exact (eq_sub_iff_add_eq.mp h).symm
  have hopt : (∫ ω, (X ω - (μ[X] - β * μ[Y]) - β * Y ω) ^ 2 ∂μ) = c := by
    rw [hloss]
    simp
  rw [isMinOn_univ_iff]
  constructor
  · intro h
    have hle := h (μ[X] - β * μ[Y], β)
    dsimp only at hle
    rw [hopt, hloss] at hle
    refine ⟨?_, ?_⟩
    · by_contra hne
      have hpos := mul_pos hVar (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
      linarith only [hle, hpos, sq_nonneg (μ[X] - b * μ[Y] - a)]
    · by_contra hne
      have hpos := sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hne))
      linarith only [hle, hpos, mul_nonneg hVar.le (sq_nonneg (b - β))]
  · rintro ⟨hb, ha⟩ ⟨a', b'⟩
    dsimp only
    rw [ha, hb, hopt, hloss]
    linarith only [mul_nonneg hVar.le (sq_nonneg (b' - β)), sq_nonneg (μ[X] - b' * μ[Y] - a')]

end MathlibExt.Probability.Statistics.LinearModel
