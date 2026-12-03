/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Analysis.Convex.Deriv

/-!
# Regular one-parameter exponential families in canonical form

A one-parameter exponential family in canonical form has densities
`p(y | θ) = h(y) exp(y θ - A(θ))` with respect to a reference measure, where `θ` is the natural
parameter and `A` the log-partition (cumulant) function. Here `h(y) dy` is a σ-finite base
measure `ν` on `ℝ`, and the family is regular: its natural parameters range over a nonempty open
convex set `R` on which `exp(y θ - A(θ))` integrates to one against `ν`, and `A` is strictly convex
and three times continuously differentiable on `R`. The log-likelihood `θ ↦ y θ - A(θ)` is then
strictly concave, and the mean map `θ ↦ A'(θ)` is strictly increasing, so `θ` is determined by
`A'(θ)`.

## Main definitions

* `MathlibExt.Probability.RegularExpFamily`: a regular one-parameter exponential family.
* `MathlibExt.Probability.RegularExpFamily.logLik`, `MathlibExt.Probability.RegularExpFamily.law`:
  the log-likelihood `y θ - A(θ)` and the law `exp(y θ - A(θ)) ν(dy)`.
* `MathlibExt.Probability.gaussianFamily`, `MathlibExt.Probability.poissonFamily`: the Gaussian
  family with known variance and the Poisson family.

## Main results

* `MathlibExt.Probability.RegularExpFamily.isProbabilityMeasure_law`: each law is a probability
  measure.
* `MathlibExt.Probability.RegularExpFamily.strictConcaveOn_logLik`: strict concavity of the
  log-likelihood in `θ`.
* `MathlibExt.Probability.RegularExpFamily.injOn_deriv_logPartition`: `θ ↦ A'(θ)` is injective
  on `R`.

## Implementation notes

The base measure, the log-partition function and the domain are data of the structure, tied
together by the normalization `∫ exp(y θ - A(θ)) ν(dy) = 1` on the domain; values of `A` outside
the domain play no role. Strict convexity and differentiability of `A` are part of the regularity
assumption, as in the source, rather than derived from the base measure. That `A'(θ)` is the mean
of the law is not formalized here.

## References

* J.-H. Du, L. Wasserman and K. Roeder, "Simultaneous inference for generalized linear models
  with unmeasured confounders", arXiv:2309.07261v5, Section 2.1 and Appendix F.1, Table F1.
-/

@[expose] public section

open MeasureTheory Real
open scoped NNReal Nat

namespace MathlibExt.Probability

/-- **Regular one-parameter exponential family in canonical form.** A σ-finite base measure `ν`
(the measure `h(y) dy`), a log-partition function `A : ℝ → ℝ` and a natural parameter domain `R`,
a nonempty open convex subset of `ℝ`, such that `∫ exp(y θ - A(θ)) ν(dy) = 1` for every `θ ∈ R`,
and `A` is three times continuously differentiable and strictly convex on `R`. The law with
natural parameter `θ` has density `exp(y θ - A(θ))` with respect to `ν` (`law`).

Source: J.-H. Du, L. Wasserman and K. Roeder, "Simultaneous inference for generalized linear
models with unmeasured confounders", arXiv:2309.07261v5,
Section 2.1. -/
structure RegularExpFamily where
  /-- The base measure `ν`, the measure `h(y) dy`. -/
  baseMeasure : Measure ℝ
  /-- The base measure is σ-finite. -/
  sigmaFinite_baseMeasure : SigmaFinite baseMeasure
  /-- The log-partition (cumulant) function `A`; only its values on `domain` matter. -/
  logPartition : ℝ → ℝ
  /-- The natural parameter domain `R`. -/
  domain : Set ℝ
  /-- The domain is open. -/
  isOpen_domain : IsOpen domain
  /-- The domain is convex. -/
  convex_domain : Convex ℝ domain
  /-- The domain is nonempty. -/
  nonempty_domain : domain.Nonempty
  /-- Normalization: `∫ exp(y θ - A(θ)) ν(dy) = 1` for every `θ` in the domain. -/
  lintegral_exp_eq_one : ∀ θ ∈ domain,
    ∫⁻ y, ENNReal.ofReal (exp (y * θ - logPartition θ)) ∂baseMeasure = 1
  /-- `A` is three times continuously differentiable on the domain. -/
  contDiffOn_logPartition : ContDiffOn ℝ 3 logPartition domain
  /-- `A` is strictly convex on the domain. -/
  strictConvexOn_logPartition : StrictConvexOn ℝ domain logPartition

namespace RegularExpFamily

variable (F : RegularExpFamily)

instance : SigmaFinite F.baseMeasure := F.sigmaFinite_baseMeasure

/-- **Log-likelihood.** `y θ - A(θ)`, the logarithm of the density of the law with natural parameter
`θ` at `y` with respect to the base measure.

Source: J.-H. Du, L. Wasserman and K. Roeder, "Simultaneous inference for generalized linear
models with unmeasured confounders", arXiv:2309.07261v5,
Section 2.1. -/
noncomputable def logLik (y θ : ℝ) : ℝ := y * θ - F.logPartition θ

/-- **Law with natural parameter `θ`.** The measure `exp(y θ - A(θ)) ν(dy)`, a probability measure
when `θ` lies in the domain (`isProbabilityMeasure_law`). -/
noncomputable def law (θ : ℝ) : Measure ℝ :=
  F.baseMeasure.withDensity fun y => ENNReal.ofReal (exp (F.logLik y θ))

/-- **The laws are probability measures.** For `θ` in the natural parameter domain, the law
`exp(y θ - A(θ)) ν(dy)` has total mass one. -/
theorem isProbabilityMeasure_law {θ : ℝ} (hθ : θ ∈ F.domain) :
    IsProbabilityMeasure (F.law θ) := by
  constructor
  rw [law, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact F.lintegral_exp_eq_one θ hθ

/-- **Strict concavity of the log-likelihood.** For each observation `y`, `θ ↦ y θ - A(θ)` is
strictly concave on the natural parameter domain.

Source: J.-H. Du, L. Wasserman and K. Roeder, "Simultaneous inference for generalized linear
models with unmeasured confounders", arXiv:2309.07261v5,
Section 2.1. -/
theorem strictConcaveOn_logLik (y : ℝ) : StrictConcaveOn ℝ F.domain (F.logLik y) := by
  have h := F.strictConvexOn_logPartition.neg
  have hlin : ConcaveOn ℝ F.domain (fun θ => y * θ) :=
    (LinearMap.mulLeft ℝ y).concaveOn F.convex_domain
  have := h.add_concaveOn hlin
  refine this.congr fun θ _ => ?_
  simp [logLik]
  ring

/-- **The mean map is strictly increasing.** `θ ↦ A'(θ)` is strictly increasing on the natural
parameter domain. -/
theorem strictMonoOn_deriv_logPartition :
    StrictMonoOn (deriv F.logPartition) F.domain :=
  F.strictConvexOn_logPartition.strictMonoOn_deriv fun θ hθ =>
    (F.contDiffOn_logPartition.differentiableOn (by norm_num)).differentiableAt
      (F.isOpen_domain.mem_nhds hθ)

/-- **The natural parameter is determined by `A'(θ)`.** `θ ↦ A'(θ)` is injective on the natural
parameter domain, so `θ` is the unique solution in the domain of `A'(θ) = m` for `m` in the
range; in the source, `A'(θ)` is the conditional mean of the response and
`θ = A'⁻¹(E[y | θ])`.

Source: J.-H. Du, L. Wasserman and K. Roeder, "Simultaneous inference for generalized linear
models with unmeasured confounders", arXiv:2309.07261v5,
Section 2.1. -/
theorem injOn_deriv_logPartition : Set.InjOn (deriv F.logPartition) F.domain :=
  F.strictMonoOn_deriv_logPartition.injOn

end RegularExpFamily

/-- **Gaussian family with known variance.** For a variance `v > 0`: base measure the centred
Gaussian law `N(0, v)`, log-partition function `A(θ) = v θ² / 2` and domain `ℝ`. The law with
natural parameter `θ` is the Gaussian law `N(v θ, v)`, of mean `A'(θ) = v θ`. (Table F1 of the
source writes this family with sufficient statistic `y / σ`; with sufficient statistic `y`, as
here, the natural parameter of `N(μ, v)` is `μ / v`.)

Source: J.-H. Du, L. Wasserman and K. Roeder, "Simultaneous inference for generalized linear models
with unmeasured confounders", arXiv:2309.07261v5, Appendix F.1, Table F1. -/
noncomputable def gaussianFamily (v : ℝ≥0) (hv : v ≠ 0) : RegularExpFamily where
  baseMeasure := ProbabilityTheory.gaussianReal 0 v
  sigmaFinite_baseMeasure := inferInstance
  logPartition θ := v * θ ^ 2 / 2
  domain := Set.univ
  isOpen_domain := isOpen_univ
  convex_domain := convex_univ
  nonempty_domain := Set.univ_nonempty
  lintegral_exp_eq_one θ _ := by
    have hint := ProbabilityTheory.integrable_exp_mul_gaussianReal (μ := 0) (v := v) θ
    have hmgf := congrFun (ProbabilityTheory.mgf_id_gaussianReal (μ := 0) (v := v)) θ
    rw [← ofReal_integral_eq_lintegral_ofReal]
    · have : ∫ y, exp (y * θ - v * θ ^ 2 / 2) ∂ProbabilityTheory.gaussianReal 0 v =
          exp (-(v * θ ^ 2 / 2)) * ∫ y, exp (θ * y) ∂ProbabilityTheory.gaussianReal 0 v := by
        rw [← integral_const_mul]
        congr 1
        ext y
        rw [← exp_add]
        ring_nf
      rw [this]
      simp only [ProbabilityTheory.mgf, id] at hmgf
      rw [hmgf, ← exp_add]
      simp
    · have := hint.const_mul (exp (-(v * θ ^ 2 / 2)))
      refine this.congr (Filter.Eventually.of_forall fun y => ?_)
      simp only
      rw [← exp_add]
      ring_nf
    · exact Filter.Eventually.of_forall fun y => (exp_pos _).le
  contDiffOn_logPartition := by fun_prop
  strictConvexOn_logPartition := by
    refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab => ?_⟩
    have hv' : (0 : ℝ) < v := by positivity
    have hxy' : 0 < (x - y) ^ 2 := by
      have : x - y ≠ 0 := sub_ne_zero.mpr hxy
      positivity
    have hb' : b = 1 - a := by linarith
    subst hb'
    simp only [smul_eq_mul]
    nlinarith [mul_pos (mul_pos hv' (mul_pos ha hb)) hxy']

/-- **Poisson family.** Base measure `∑ₖ δ_k / k!` on the natural numbers, log-partition function
`A(θ) = e^θ` and domain `ℝ`. The law with natural parameter `θ` is the Poisson law with mean
`A'(θ) = e^θ`.

Source: J.-H. Du, L. Wasserman and K. Roeder, "Simultaneous inference for generalized linear
models with unmeasured confounders", arXiv:2309.07261v5,
Appendix F.1, Table F1. -/
noncomputable def poissonFamily : RegularExpFamily where
  baseMeasure := Measure.sum fun n : ℕ => ENNReal.ofReal (1 / (n ! : ℝ)) • Measure.dirac (n : ℝ)
  sigmaFinite_baseMeasure := by
    have : IsFiniteMeasure
        (Measure.sum fun n : ℕ => ENNReal.ofReal (1 / (n ! : ℝ)) • Measure.dirac (n : ℝ)) := by
      constructor
      rw [Measure.sum_apply _ MeasurableSet.univ]
      simp only [smul_apply, measure_univ, smul_eq_mul, mul_one]
      have hs : Summable fun n : ℕ => 1 / (n ! : ℝ) := by
        simpa using Real.summable_pow_div_factorial 1
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs]
      exact ENNReal.ofReal_lt_top
    infer_instance
  logPartition := exp
  domain := Set.univ
  isOpen_domain := isOpen_univ
  convex_domain := convex_univ
  nonempty_domain := Set.univ_nonempty
  lintegral_exp_eq_one θ _ := by
    rw [lintegral_sum_measure]
    simp only [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
    set r : ℝ≥0 := ⟨exp θ, (exp_pos θ).le⟩ with hr
    have h := ProbabilityTheory.hasSum_one_poissonMeasure r
    have hnn : ∀ n : ℕ, 0 ≤ exp (-(r : ℝ)) * (r : ℝ) ^ n / (n ! : ℝ) := fun n =>
      div_nonneg (mul_nonneg (exp_pos _).le (pow_nonneg r.2 _)) (Nat.cast_nonneg _)
    have key : ∀ n : ℕ, ENNReal.ofReal (1 / (n ! : ℝ)) * ENNReal.ofReal (exp (n * θ - exp θ)) =
        ENNReal.ofReal (exp (-(r : ℝ)) * (r : ℝ) ^ n / (n ! : ℝ)) := fun n => by
      rw [← ENNReal.ofReal_mul (show (0 : ℝ) ≤ 1 / (n ! : ℝ) by positivity)]
      congr 1
      have hr' : (r : ℝ) = exp θ := rfl
      rw [hr', show (n : ℝ) * θ - exp θ = -exp θ + n * θ by ring, exp_add, exp_nat_mul]
      field_simp
    rw [tsum_congr key, ← ENNReal.ofReal_tsum_of_nonneg hnn h.summable, h.tsum_eq,
      ENNReal.ofReal_one]
  contDiffOn_logPartition := contDiff_exp.contDiffOn
  strictConvexOn_logPartition := strictConvexOn_exp

end MathlibExt.Probability
