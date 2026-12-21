/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.LinearModel.FittedProjection
public import MathlibExt.Probability.Distributions.GaussianCdf
public import MathlibExt.Analysis.SpecialFunctions.Trigonometric.HarmonicSeasonalRegression
public import Mathlib.Probability.Independence.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Serfling cyclic regression for epidemic surveillance

The seasonal regression has an intercept, linear trend, and `K` sine/cosine harmonics of a
positive period `P`. Set `quadratic = true` to fit an additional quadratic trend; the default
is the original linear-trend model. The disabled quadratic column is zero and its coefficient
is ignored. Least squares uses only the supplied epidemic-free training observations.
A minimizer exists even when those observations do not identify the coefficients.

An alert is a *strict* exceedance of the fitted baseline plus a normal quantile times the
estimated residual standard deviation. The excess count sums positive deviations from the
baseline **only at alert times**. Exact pointwise size applies to the oracle baseline and
positive true standard deviation, not to parameters estimated from the same observations.

## Sources

* C. I. Siettos and L. Russo, *Mathematical modeling of infectious disease dynamics*, Virulence
  4 (2013), 295–306, https://doi.org/10.4161/viru.24041, section "Statistical-Based Methods for
  Epidemic Surveillance", "Regression methods": cyclic regression, Gaussian errors,
  epidemic-free fitting and their two-sided threshold alert. The one-sided normal-quantile
  rule adapts their two-sided rule, and its oracle size is derived here.
* R. E. Serfling, *Methods for current statistical analysis of excess pneumonia-influenza
  deaths*, Public Health Reports 78 (1963), 494–506, https://doi.org/10.2307/4591848.
-/

@[expose] public section

open Finset Matrix MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace Domains.Biology.Epidemiology.Serfling

/-- Columns of a Serfling regression: intercept, linear and optional quadratic trends, followed
by cosine (`false`) and sine (`true`) columns for harmonics `1, …, K`. The quadratic column
is zero when disabled, so its coefficient is ignored. -/
abbrev Column (K : ℕ) := Fin 3 ⊕ (Fin K × Bool)

/-- The Serfling design row at real time `t`, for seasonal period `P`. In surveillance `P > 0`;
weekly observations use `P = 52`, and four-week periods use `P = 13`. Harmonic `k` is numbered
`k.val + 1`, so the zero-frequency term is the separate intercept. The quadratic trend column
is `t²` only when `quadratic = true`; otherwise it is zero. -/
noncomputable def designRow {K : ℕ} (P t : ℝ) (quadratic : Bool := false) : Column K → ℝ
  | .inl j => if j = 0 then 1 else if j = 1 then t else if quadratic then t ^ 2 else 0
  | .inr (k, b) => if b then Real.sin (2 * Real.pi * (k.val + 1) * t / P)
      else Real.cos (2 * Real.pi * (k.val + 1) * t / P)

/-- **Serfling cyclic regression baseline.** For coefficients `β`, time `t` and period `P > 0`,
the baseline is `θ₀ + θ₁ t + ∑ₖ (γₖ cos(2πkt/P) + δₖ sin(2πkt/P))`, with `k = 1, …, K`.
Setting `quadratic = true` includes the additional fitted term `θ₂ t²`; by default that column
is zero and `θ₂` is ignored.
This is the regression model of Siettos and Russo (2013), "Regression methods", with the
optional square term mentioned there. -/
noncomputable def baseline {K : ℕ} (P : ℝ) (β : Column K → ℝ) (t : ℝ)
    (quadratic : Bool := false) : ℝ :=
  ∑ j, designRow P t quadratic j * β j

private theorem baseline_eq {K : ℕ} (P : ℝ) (β : Column K → ℝ) (t : ℝ) (quadratic : Bool) :
    baseline P β t quadratic = β (.inl 0) + β (.inl 1) * t +
      (if quadratic then β (.inl 2) * t ^ 2 else 0) +
      ∑ k : Fin K, (β (.inr (k, false)) * Real.cos (2 * Real.pi * (k.val + 1) * t / P) +
        β (.inr (k, true)) * Real.sin (2 * Real.pi * (k.val + 1) * t / P)) := by
  cases quadratic <;> simp [baseline, designRow, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Fin.sum_univ_three, mul_comm, add_comm, add_assoc]

/-- The seasonal baseline is linear in its coefficients, despite its nonlinear dependence
on time. This permits ordinary linear least squares. -/
theorem baseline_add {K : ℕ} (P : ℝ) (β γ : Column K → ℝ) (t : ℝ) (quadratic : Bool) :
    baseline P (β + γ) t quadratic = baseline P β t quadratic + baseline P γ t quadratic := by
  simp [baseline, mul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of the Serfling baseline in its coefficients. Together with
`baseline_add`, this states linearity over `ℝ` for both choices of the quadratic trend. -/
theorem baseline_smul {K : ℕ} (P a : ℝ) (β : Column K → ℝ) (t : ℝ) (quadratic : Bool) :
    baseline P (a • β) t quadratic = a * baseline P β t quadratic := by
  unfold baseline
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp [mul_left_comm]

/-- The design matrix formed from the supplied epidemic-free training times. It deliberately
contains no rows for excluded epidemic observations. -/
noncomputable def design {K n : ℕ} (P : ℝ) (time : Fin n → ℝ) (quadratic : Bool := false) :
    Matrix (Fin n) (Column K) ℝ :=
  fun i => designRow P (time i) quadratic

/-- Residual sum of squares on the supplied epidemic-free observations, with no full-rank
assumption. Distinct coefficient vectors may give the same fitted training values. -/
noncomputable def residualSumSquares {K n : ℕ} (P : ℝ) (time y : Fin n → ℝ)
    (β : Column K → ℝ) (quadratic : Bool := false) : ℝ :=
  ∑ i, (y i - baseline P β (time i) quadratic) ^ 2

private theorem residualSumSquares_eq_norm_sq {K n : ℕ} (P : ℝ) (time y : Fin n → ℝ)
    (β : EuclideanSpace ℝ (Column K)) (quadratic : Bool) :
    residualSumSquares P time y β.ofLp quadratic =
      ‖WithLp.toLp 2 y - (design (K := K) P time quadratic).toEuclideanLin β‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  rfl

/-- **Epidemic-free least squares always has a solution.** For any finite training times and
responses, including an empty or rank-deficient design, a coefficient vector minimizes the
Serfling residual sum of squares. This is an instance of ordinary finite-dimensional least
squares; it claims neither uniqueness nor a false-alarm guarantee for estimated parameters. -/
theorem exists_leastSquares {K n : ℕ} (P : ℝ) (time y : Fin n → ℝ)
    (quadratic : Bool := false) :
    ∃ β : Column K → ℝ, ∀ γ : Column K → ℝ,
      residualSumSquares P time y β quadratic ≤ residualSumSquares P time y γ quadratic := by
  obtain ⟨β, hβ, _⟩ :=
    (MathlibExt.Probability.Statistics.LinearModel.least_squares_fitted_projection
      (design (K := K) P time quadratic) (WithLp.toLp 2 y)).2.1
  refine ⟨β.ofLp, fun γ => ?_⟩
  rw [residualSumSquares_eq_norm_sq P time y β quadratic,
    residualSumSquares_eq_norm_sq P time y (WithLp.toLp 2 γ) quadratic]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hβ (WithLp.toLp 2 γ))

/-- A choice of an epidemic-free least-squares coefficient vector. For a rank-deficient design,
this choice need not give unique predictions away from the training times. -/
noncomputable def fit {K n : ℕ} (P : ℝ) (time y : Fin n → ℝ)
    (quadratic : Bool := false) : Column K → ℝ :=
  Classical.choose (exists_leastSquares (K := K) P time y quadratic)

/-- The chosen fit minimizes the residual sum of squares on the supplied training observations,
with the same choice of whether to include a quadratic trend. -/
theorem fit_minimizes {K n : ℕ} (P : ℝ) (time y : Fin n → ℝ) (γ : Column K → ℝ)
    (quadratic : Bool := false) :
    residualSumSquares P time y (fit (K := K) P time y quadratic) quadratic ≤
      residualSumSquares P time y γ quadratic :=
  Classical.choose_spec (exists_leastSquares (K := K) P time y quadratic) γ

/-- The independent Gaussian-error Serfling model, with positive seasonal period `0 < P`.
At each positive integer time `t + 1`, the response is the baseline (with the chosen quadratic
trend convention) plus `ε t`, and the errors have common law `N(0, σ²)` and are jointly
independent. The real-valued Gaussian model approximates surveillance counts; it is not a
nonnegative integer-valued count model. Zero standard deviation is allowed in this definition. -/
structure IsModel {Ω : Type*} [MeasurableSpace Ω] {K : ℕ} (μ : Measure Ω)
    (P : ℝ) (β : Column K → ℝ) (σ : ℝ≥0) (y ε : ℕ → Ω → ℝ)
    (quadratic : Bool := false) : Prop where
  period_pos : 0 < P
  observation : ∀ t ω, y t ω = baseline P β (t + 1) quadratic + ε t ω
  error_law : ∀ t, HasLaw (ε t) (gaussianReal 0 (σ ^ 2)) μ
  independent : iIndepFun ε μ

/-- **Pointwise one-sided Serfling alert.** For any baseline value `μhat`, scale `σhat` and
response `y`, the alert is the strict inequality `μhat + Φ⁻¹(1 - α) σhat < y`. In surveillance
one supplies the fitted baseline and residual standard deviation; `measureReal_alert` instead
uses their true values. This one-sided rule adapts the two-sided rule `|y(t) - μ| > k` that
Siettos and Russo (2013), "Regression methods", display, with a threshold from a confidence
interval. The meaningful normal-quantile levels have `0 < α < 1`; outside
that interval the underlying `cdfQuantile` uses its documented junk value. -/
noncomputable def alert (α μhat σhat y : ℝ) : Prop :=
  μhat + cdfQuantile (gaussianReal 0 1) (1 - α) * σhat < y

/-- **Excess count during alert periods.** Over a finite set of observation times, sum
`max (y(t) - μhat(t)) 0` only at the times satisfying the pointwise alert rule. -/
noncomputable def excessCount (times : Finset ℕ) (α σhat : ℝ) (μhat y : ℕ → ℝ) : ℝ := by
  classical
  exact ∑ t ∈ times, if alert α (μhat t) σhat (y t) then max (y t - μhat t) 0 else 0

private theorem harmonic_amplitude_phase (γ δ θ : ℝ) :
    γ * Real.cos θ + δ * Real.sin θ =
      Real.sqrt (γ ^ 2 + δ ^ 2) * Real.cos (θ - Complex.arg ⟨γ, δ⟩) := by
  simpa [Real.seasonalComponent] using
    (Real.seasonalComponent_spec (ω := 1) one_ne_zero γ δ 0 0).1 θ

/-- **Amplitude–phase form and realizability of the Serfling harmonics.** The baseline is its
intercept and linear trend, plus the quadratic term when enabled, plus harmonics with amplitudes
`√(γₖ² + δₖ²)` and quadrant-aware phases `arg(γₖ + δₖ i)`;
a zero coefficient pair has phase zero. Each phase satisfies `tan φₖ = δₖ / γₖ`, using Lean's
totalized tangent and division (`x / 0 = 0`), not an inverse-tangent choice of quadrant.
Conversely, every amplitude `A ≥ 0` and real phase `φ` is realized, at every angle, by some
coefficient pair with amplitude exactly `A`. Thus arbitrary nonnegative amplitudes and phases
are represented by the coefficient-linear seasonal model. Phases of waves are understood
modulo `2π`; no equality of an arbitrary `φ` with the principal argument is claimed.
The baseline is from Siettos and Russo (2013), "Regression methods"; the identities follow
from standard trigonometric formulas. -/
theorem baseline_amplitudePhase {K : ℕ} (P : ℝ) (β : Column K → ℝ) (t : ℝ)
    (quadratic : Bool := false) :
    (baseline P β t quadratic = β (.inl 0) + β (.inl 1) * t +
      (if quadratic then β (.inl 2) * t ^ 2 else 0) +
      ∑ k : Fin K, Real.sqrt (β (.inr (k, false)) ^ 2 + β (.inr (k, true)) ^ 2) *
        Real.cos (2 * Real.pi * (k.val + 1) * t / P -
          Complex.arg ⟨β (.inr (k, false)), β (.inr (k, true))⟩)) ∧
    (∀ k : Fin K, Real.tan (Complex.arg ⟨β (.inr (k, false)), β (.inr (k, true))⟩) =
      β (.inr (k, true)) / β (.inr (k, false))) ∧
    (∀ A : ℝ, 0 ≤ A → ∀ φ : ℝ, ∃ γ δ : ℝ,
      Real.sqrt (γ ^ 2 + δ ^ 2) = A ∧
      ∀ θ : ℝ, γ * Real.cos θ + δ * Real.sin θ = A * Real.cos (θ - φ)) := by
  refine ⟨?_, fun k => ?_, fun A hA φ => ?_⟩
  · rw [baseline_eq]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    exact harmonic_amplitude_phase _ _ _
  · exact Complex.tan_arg _
  · refine ⟨A * Real.cos φ, A * Real.sin φ, ?_, fun θ => ?_⟩
    · have hsq : (A * Real.cos φ) ^ 2 + (A * Real.sin φ) ^ 2 = A ^ 2 := by
        calc
          _ = A ^ 2 * (Real.sin φ ^ 2 + Real.cos φ ^ 2) := by ring
          _ = A ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]
      rw [hsq, Real.sqrt_sq hA]
    · rw [Real.cos_sub]
      ring

/-- **Oracle pointwise false-alarm probability, derived here for the one-sided rule.**
If an error has law `N(0, σ²)` with `σ > 0`,
and `0 < α < 1`, the strict alert at the *true* baseline and standard deviation has probability
exactly `α`. Independence across times is not needed for this one-time statement. It does not
assert this size for fitted parameters, include their estimation uncertainty, or control the
probability of at least one false alert across several times. -/
theorem measureReal_alert {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ε : Ω → ℝ} {σ : ℝ≥0} (hσ : 0 < σ)
    (hε : HasLaw ε (gaussianReal 0 (σ ^ 2)) μ) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (m : ℝ) : μ.real {ω | alert α m σ (m + ε ω)} = α := by
  let z := cdfQuantile (gaussianReal 0 1) (1 - α)
  have hevent : {ω | alert α m σ (m + ε ω)} = ε ⁻¹' Ioi (z * σ) := by
    ext ω
    simp only [alert, z, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioi,
      add_lt_add_iff_left]
  have hσr : 0 < (σ : ℝ) := by exact_mod_cast hσ
  have hv : σ ^ 2 ≠ 0 := pow_ne_zero _ hσ.ne'
  have hstd : cdf (gaussianReal 0 (σ ^ 2)) (z * σ) = cdf (gaussianReal 0 1) z := by
    rw [cdf_gaussianReal_eq_std 0 (z * σ) hv]
    simp [Real.sqrt_sq σ.coe_nonneg, hσr.ne']
  have hz : cdf (gaussianReal 0 1) z = 1 - α :=
    cdf_cdfQuantile_eq_of_continuous _ (continuous_cdf_gaussianReal 0 one_ne_zero)
      ⟨by linarith [hα.2], by linarith [hα.1]⟩
  have hmass : μ.real (ε ⁻¹' Ioi (z * σ)) =
      (gaussianReal 0 (σ ^ 2)).real (Ioi (z * σ)) := by
    rw [← hε.map_eq, map_measureReal_apply_of_aemeasurable hε.aemeasurable measurableSet_Ioi]
  rw [hevent, hmass, ← Set.compl_Iic, measureReal_compl measurableSet_Iic,
    probReal_univ, ← cdf_eq_real, hstd, hz]
  ring

/-- **Oracle size for an observation of the Serfling model.** At every positive integer time,
the strict alert at the model's true baseline and positive true standard deviation has
probability `α` for `0 < α < 1`. This is pointwise only; the model's independence hypothesis
does not supply a multiple-testing or fitted-parameter guarantee. -/
theorem IsModel.measureReal_alert {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {K : ℕ}
    {P : ℝ} {β : Column K → ℝ} {σ : ℝ≥0} {y ε : ℕ → Ω → ℝ} {quadratic : Bool}
    (h : IsModel μ P β σ y ε quadratic) (hσ : 0 < σ) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (t : ℕ) : μ.real {ω | alert α (baseline P β (t + 1) quadratic) σ (y t ω)} = α := by
  simp_rw [h.observation]
  exact Domains.Biology.Epidemiology.Serfling.measureReal_alert hσ (h.error_law t) hα _

end Domains.Biology.Epidemiology.Serfling
