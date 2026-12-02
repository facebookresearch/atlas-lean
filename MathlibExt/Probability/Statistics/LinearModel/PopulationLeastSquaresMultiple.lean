/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.Filter.Extr
public import MathlibExt.Probability.Statistics.CovarianceMatrix

/-!
# Population least squares with several predictors and an intercept

Let `Y` and `X i` (`i` in a finite type `ι`) be square-integrable real random variables on a
probability space, and let `β : ι → ℝ` make the residual `Y - ∑ i, β i * X i` uncorrelated with
every predictor `X i` (the population normal equations). The proofs split the expected squared
residual of an intercept `a` and slopes `b` as

`E[(Y - a - ∑ i, b i * X i)²]`
`  = Var[Y - ∑ i, β i * X i] + Var[∑ i, (b i - β i) * X i] + (E[Y] - ∑ i, b i * E[X i] - a)²`,

so `(a, b)` minimizes it exactly when `∑ i, (b i - β i) * X i` has variance zero and
`a = E[Y] - ∑ i, b i * E[X i]`. When the covariance matrix of the predictors is positive definite,
which holds exactly when every combination `∑ i, d i * X i` with `d ≠ 0` has positive variance,
the minimizer is unique, with slopes `β`. In a linear model `Y = c + ∑ i, β i * X i + ε` whose
error `ε` is square-integrable and uncorrelated with every predictor, the residual
`Y - ∑ i, β i * X i` is `c + ε`, so the model's slopes `β` satisfy the hypothesis.

## Main results

* `isMinOn_population_least_squares_multiple_iff`: the minimizers of the expected squared
  residual.
* `isMinOn_population_least_squares_multiple_iff_of_posDef`: with a positive definite covariance
  matrix of the predictors, the unique minimizer is `(E[Y] - ∑ i, β i * E[X i], β)`.
* `posDef_covariance_matrix_iff`: the covariance matrix of square-integrable random variables is
  positive definite if and only if every nonzero combination of them has positive variance.

The case of one predictor is `isMinOn_population_least_squares_iff` in
`MathlibExt.Probability.Statistics.LinearModel.PopulationLeastSquares`.
-/

public section

open Matrix MeasureTheory ProbabilityTheory

namespace MathlibExt.Probability.Statistics.LinearModel

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype ι]

/-- **Population least squares with several predictors.** Let `Y` and `X i`, for `i` in a finite
type `ι`, be square-integrable real random variables under the probability measure `μ`, and let
`β : ι → ℝ` make the residual `Y - ∑ i, β i * X i` uncorrelated with every `X i`. Among all pairs
`(a, b)` of an intercept `a : ℝ` and slopes `b : ι → ℝ`, the expected squared residual
`∫ ω, (Y ω - a - ∑ i, b i * X i ω) ^ 2 ∂μ` is minimized exactly at the pairs for which the
combination `∑ i, (b i - β i) * X i` has variance zero and `a = μ[Y] - ∑ i, b i * μ[X i]`. In
particular `(μ[Y] - ∑ i, β i * μ[X i], β)` is a minimizer. -/
theorem isMinOn_population_least_squares_multiple_iff {Y : Ω → ℝ} {X : ι → Ω → ℝ}
    (hY : MemLp Y 2 μ) (hX : ∀ i, MemLp (X i) 2 μ) {β : ι → ℝ}
    (hβ : ∀ i, cov[fun ω ↦ Y ω - ∑ j, β j * X j ω, X i; μ] = 0) (a : ℝ) (b : ι → ℝ) :
    IsMinOn (fun p : ℝ × (ι → ℝ) ↦ ∫ ω, (Y ω - p.1 - ∑ i, p.2 i * X i ω) ^ 2 ∂μ) Set.univ
        (a, b) ↔
      Var[fun ω ↦ ∑ i, (b i - β i) * X i ω; μ] = 0 ∧ a = μ[Y] - ∑ i, b i * μ[X i] := by
  -- `r` is the residual at the slopes `β`.
  set r : Ω → ℝ := fun ω ↦ Y ω - ∑ j, β j * X j ω with hr_def
  have hZ (c : ι → ℝ) : MemLp (fun ω ↦ ∑ i, c i * X i ω) 2 μ :=
    memLp_finsetSum _ fun i _ ↦ (hX i).const_mul (c i)
  have hr : MemLp r 2 μ := hY.sub (hZ β)
  have hmeanZ (c : ι → ℝ) : μ[fun ω ↦ ∑ i, c i * X i ω] = ∑ i, c i * μ[X i] := by
    rw [integral_finsetSum _ fun i _ ↦ ((hX i).const_mul (c i)).integrable one_le_two]
    simp only [integral_const_mul]
  have hmeanr : μ[r] = μ[Y] - ∑ i, β i * μ[X i] := by
    rw [hr_def, integral_sub (hY.integrable one_le_two) ((hZ β).integrable one_le_two), hmeanZ]
  have hcovZ (c : ι → ℝ) : cov[r, fun ω ↦ ∑ i, c i * X i ω; μ] = 0 := by
    rw [covariance_fun_sum_right (fun i ↦ (hX i).const_mul (c i)) hr]
    simp only [covariance_const_mul_right, hβ, mul_zero, Finset.sum_const_zero]
  have hvar0 : Var[fun _ : Ω ↦ (0 : ℝ); μ] = 0 := variance_zero μ
  -- The expected squared residual of `(a', b')`.
  have hloss (a' : ℝ) (b' : ι → ℝ) : (∫ ω, (Y ω - a' - ∑ i, b' i * X i ω) ^ 2 ∂μ) =
      Var[r; μ] + Var[fun ω ↦ ∑ i, (b' i - β i) * X i ω; μ] +
        (μ[Y] - ∑ i, b' i * μ[X i] - a') ^ 2 := by
    have hZb : MemLp (fun ω ↦ ∑ i, (b' i - β i) * X i ω) 2 μ := hZ _
    have hrZ : MemLp (fun ω ↦ r ω - ∑ i, (b' i - β i) * X i ω) 2 μ := hr.sub hZb
    have hW : MemLp (fun ω ↦ r ω - ∑ i, (b' i - β i) * X i ω - a') 2 μ :=
      hrZ.sub (memLp_const a')
    have hdecomp (ω : Ω) :
        Y ω - a' - ∑ i, b' i * X i ω = r ω - ∑ i, (b' i - β i) * X i ω - a' := by
      simp only [hr_def, sub_mul, Finset.sum_sub_distrib]
      ring
    have hmean : μ[fun ω ↦ r ω - ∑ i, (b' i - β i) * X i ω - a'] =
        μ[Y] - ∑ i, b' i * μ[X i] - a' := by
      rw [integral_sub (hrZ.integrable one_le_two) (integrable_const a'),
        integral_sub (hr.integrable one_le_two) (hZb.integrable one_le_two), integral_const,
        hmeanZ, hmeanr]
      simp only [probReal_univ, smul_eq_mul, one_mul, sub_mul, Finset.sum_sub_distrib]
      ring
    have hvar : Var[fun ω ↦ r ω - ∑ i, (b' i - β i) * X i ω - a'; μ] =
        Var[r; μ] + Var[fun ω ↦ ∑ i, (b' i - β i) * X i ω; μ] := by
      rw [variance_sub_const hrZ.aestronglyMeasurable, variance_fun_sub hr hZb, hcovZ]
      ring
    have h := variance_eq_sub hW
    simp only [Pi.pow_apply, hmean, hvar] at h
    simp only [hdecomp]
    linarith only [h]
  have hopt : (∫ ω, (Y ω - (μ[Y] - ∑ i, β i * μ[X i]) - ∑ i, β i * X i ω) ^ 2 ∂μ) = Var[r; μ] := by
    rw [hloss]
    simp [hvar0]
  rw [isMinOn_univ_iff]
  constructor
  · intro h
    have hle := h (μ[Y] - ∑ i, β i * μ[X i], β)
    dsimp only at hle
    rw [hopt, hloss] at hle
    have hv := variance_nonneg (fun ω ↦ ∑ i, (b i - β i) * X i ω) μ
    have hs := sq_nonneg (μ[Y] - ∑ i, b i * μ[X i] - a)
    refine ⟨by linarith only [hle, hv, hs], ?_⟩
    have hs0 : (μ[Y] - ∑ i, b i * μ[X i] - a) ^ 2 = 0 := by linarith only [hle, hv, hs]
    linarith only [pow_eq_zero_iff two_ne_zero |>.mp hs0]
  · rintro ⟨hv, ha⟩ ⟨a', b'⟩
    dsimp only
    rw [hloss, hloss, hv, ha]
    have hv' := variance_nonneg (fun ω ↦ ∑ i, (b' i - β i) * X i ω) μ
    have hs := sq_nonneg (μ[Y] - ∑ i, b' i * μ[X i] - a')
    simp only [sub_self, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    linarith only [hv', hs]

/-- **Positive definite covariance matrix.** Let `X i`, for `i` in a finite type `ι`, be
square-integrable real random variables under the probability measure `μ`. The covariance matrix
with entries `cov[X i, X j; μ]` is positive definite if and only if every combination
`∑ i, d i * X i` with `d ≠ 0` has positive variance. -/
theorem posDef_covariance_matrix_iff {X : ι → Ω → ℝ} (hX : ∀ i, MemLp (X i) 2 μ) :
    (Matrix.of fun i j ↦ cov[X i, X j; μ]).PosDef ↔
      ∀ d : ι → ℝ, d ≠ 0 → 0 < Var[fun ω ↦ ∑ i, d i * X i ω; μ] := by
  have hv (d : ι → ℝ) : Var[fun ω ↦ ∑ i, d i * X i ω; μ] =
      star d ⬝ᵥ ((Matrix.of fun i j ↦ cov[X i, X j; μ]) *ᵥ d) := by
    rw [star_trivial]
    exact
      MathlibExt.Probability.Finance.PortfolioVariance.portfolio_variance_eq_dotProduct_mulVec hX
  simp only [Matrix.posDef_iff_dotProduct_mulVec, (posSemidef_covariance_matrix hX).isHermitian,
    true_and, hv]

/-- **Population least squares with several predictors, unique minimizer.** Let `Y` and `X i`,
for `i` in a finite type `ι`, be square-integrable real random variables under the probability
measure `μ`, and let `β : ι → ℝ` make the residual `Y - ∑ i, β i * X i` uncorrelated with every
`X i`. Suppose the covariance matrix of the predictors, with entries `cov[X i, X j; μ]`, is
positive definite. Then among all pairs `(a, b)` of an intercept and slopes, the expected squared
residual `∫ ω, (Y ω - a - ∑ i, b i * X i ω) ^ 2 ∂μ` is minimized exactly at `b = β` and
`a = μ[Y] - ∑ i, β i * μ[X i]`. -/
theorem isMinOn_population_least_squares_multiple_iff_of_posDef {Y : Ω → ℝ} {X : ι → Ω → ℝ}
    (hY : MemLp Y 2 μ) (hX : ∀ i, MemLp (X i) 2 μ) {β : ι → ℝ}
    (hβ : ∀ i, cov[fun ω ↦ Y ω - ∑ j, β j * X j ω, X i; μ] = 0)
    (hpos : (Matrix.of fun i j ↦ cov[X i, X j; μ]).PosDef) (a : ℝ) (b : ι → ℝ) :
    IsMinOn (fun p : ℝ × (ι → ℝ) ↦ ∫ ω, (Y ω - p.1 - ∑ i, p.2 i * X i ω) ^ 2 ∂μ) Set.univ
        (a, b) ↔
      b = β ∧ a = μ[Y] - ∑ i, β i * μ[X i] := by
  rw [isMinOn_population_least_squares_multiple_iff hY hX hβ]
  rw [posDef_covariance_matrix_iff hX] at hpos
  constructor
  · rintro ⟨hv, ha⟩
    have hb : b = β := by
      by_contra hne
      have hd : (fun i ↦ b i - β i) ≠ 0 := fun h ↦
        hne (funext fun i ↦ sub_eq_zero.mp (congrFun h i))
      exact (hpos _ hd).ne' hv
    exact ⟨hb, hb ▸ ha⟩
  · rintro ⟨rfl, ha⟩
    have hvar0 : Var[fun _ : Ω ↦ (0 : ℝ); μ] = 0 := variance_zero μ
    exact ⟨by simp [hvar0], ha⟩

end MathlibExt.Probability.Statistics.LinearModel
