/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Moments of the exponential distribution

Mathlib defines the exponential law of rate `r` as `expMeasure r := gammaMeasure 1 r`, with
density `r * exp (-(r * x))` on `[0, ∞)`. This file computes its moments: the `n`-th moment is
`n! / r ^ n`; in particular the mean is `r⁻¹`, the second moment is `2 / r ^ 2` and the variance
is `r⁻¹ ^ 2`. The results are transported to random variables via `HasLaw`. It also gives the
characteristic function `r / (r - i u)`, the probability that the first of two independent
exponential clocks rings first, and the distribution function of a random variable with law
`expMeasure r`, which is `1 - exp (-(r x))` at every `x ≥ 0`.

## Main results

* `ProbabilityTheory.integral_expMeasure_eq_setIntegral`: integrals against `expMeasure r` as
  integrals of `r * exp (-(r * x)) * f x` over `Ioi 0`.
* `ProbabilityTheory.integrable_pow_expMeasure`, `ProbabilityTheory.integral_pow_expMeasure`:
  `∫ x, x ^ n ∂(expMeasure r) = n ! / r ^ n`.
* `ProbabilityTheory.integrable_id_expMeasure`, `ProbabilityTheory.integral_id_expMeasure`:
  the mean is `r⁻¹`.
* `ProbabilityTheory.integral_sq_expMeasure`: the second moment is `2 / r ^ 2`.
* `ProbabilityTheory.variance_id_expMeasure`: the variance is `r⁻¹ ^ 2`.
* `ProbabilityTheory.charFun_expMeasure`: the characteristic function is `r / (r - i u)`.
* `ProbabilityTheory.HasLaw.integral_eq_inv_of_expMeasure`,
  `ProbabilityTheory.HasLaw.variance_eq_of_expMeasure`: the same for a random variable with
  law `expMeasure r`.
* `ProbabilityTheory.prod_expMeasure_real_lt`,
  `ProbabilityTheory.measureReal_lt_of_hasLaw_expMeasure`: competing exponential clocks, for
  independent `X ~ Exp(a)` and `Y ~ Exp(b)`, `P(X < Y) = a / (a + b)`.
* `ProbabilityTheory.measureReal_le_of_hasLaw_expMeasure`: `P(X ≤ x) = 1 - exp (-(r x))` for
  `X ~ Exp(r)` and `x ≥ 0`.

## References

* W. Feller, *An Introduction to Probability Theory and Its Applications*, Vol. II, 2nd ed.
  (1971), §I.3.
-/

open MeasureTheory Set Real

open scoped Nat

namespace ProbabilityTheory

@[expose] public section

noncomputable section

/-- The rate-`r` exponential density times `f`, as an indicator on `Ici 0`. -/
lemma gammaPDFReal_one_eq_indicator {r : ℝ} (f : ℝ → ℝ) :
    (fun x => gammaPDFReal 1 r x * f x)
      = (Ici (0 : ℝ)).indicator (fun x => r * exp (-(r * x)) * f x) := by
  funext x
  by_cases hx : 0 ≤ x
  · simp [gammaPDFReal, hx]
  · simp [gammaPDFReal, hx]

/-- Integrals against the exponential law of rate `r > 0` are integrals of
`r * exp (-(r * x)) * f x` over `(0, ∞)`. -/
theorem integral_expMeasure_eq_setIntegral {r : ℝ} (hr : 0 < r) (f : ℝ → ℝ) :
    ∫ x, f x ∂(expMeasure r) = ∫ x in Ioi 0, r * exp (-(r * x)) * f x := by
  rw [expMeasure, integral_gammaMeasure_eq_integral_smul]
  simp_rw [toReal_gammaPDF one_pos hr, smul_eq_mul]
  rw [gammaPDFReal_one_eq_indicator, integral_indicator measurableSet_Ici,
    integral_Ici_eq_integral_Ioi]

/-- A function is integrable against the exponential law of rate `r > 0` iff
`r * exp (-(r * x)) * f x` is integrable on `(0, ∞)`. -/
theorem integrable_expMeasure_iff {r : ℝ} (hr : 0 < r) {f : ℝ → ℝ} :
    Integrable f (expMeasure r)
      ↔ IntegrableOn (fun x => r * exp (-(r * x)) * f x) (Ioi 0) := by
  rw [expMeasure, integrable_gammaMeasure_iff]
  simp_rw [toReal_gammaPDF one_pos hr, smul_eq_mul]
  rw [gammaPDFReal_one_eq_indicator, integrable_indicator_iff measurableSet_Ici,
    integrableOn_Ici_iff_integrableOn_Ioi]

/-- Rewriting `x ^ n` times the exponential density in the gamma-integrand form. -/
lemma pow_eq_rpow_mul_exp (r x : ℝ) (n : ℕ) :
    r * exp (-(r * x)) * x ^ n = r * (x ^ (((n + 1 : ℕ) : ℝ) - 1) * exp (-(r * x))) := by
  rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, rpow_natCast]
  ring

/-- All moments of the exponential law are finite. -/
theorem integrable_pow_expMeasure {r : ℝ} (hr : 0 < r) (n : ℕ) :
    Integrable (fun x => x ^ n) (expMeasure r) := by
  rw [integrable_expMeasure_iff hr]
  have h : IntegrableOn (fun x => r * (x ^ (((n + 1 : ℕ) : ℝ) - 1) * exp (-(r * x))))
      (Ioi 0) :=
    (integrableOn_rpow_mul_exp_neg_mul_Ioi (a := ((n + 1 : ℕ) : ℝ)) (by positivity) hr).const_mul r
  exact h.congr_fun (fun x _ => (pow_eq_rpow_mul_exp r x n).symm) measurableSet_Ioi

/-- The `n`-th moment of the exponential law of rate `r > 0` is `n! / r ^ n`. -/
theorem integral_pow_expMeasure {r : ℝ} (hr : 0 < r) (n : ℕ) :
    ∫ x, x ^ n ∂(expMeasure r) = n ! / r ^ n := by
  rw [integral_expMeasure_eq_setIntegral hr,
    setIntegral_congr_fun measurableSet_Ioi (fun x _ => pow_eq_rpow_mul_exp r x n),
    integral_const_mul, integral_rpow_mul_exp_neg_mul_Ioi (by positivity) hr]
  rw [Nat.cast_add, Nat.cast_one, Gamma_nat_eq_factorial, ← Nat.cast_succ, rpow_natCast]
  rw [one_div, inv_pow, pow_succ]
  field_simp

/-- The identity is integrable against the exponential law. -/
theorem integrable_id_expMeasure {r : ℝ} (hr : 0 < r) : Integrable id (expMeasure r) := by
  simpa [Function.id_def] using integrable_pow_expMeasure hr 1

/-- The mean of the exponential law of rate `r > 0` is `r⁻¹`. -/
theorem integral_id_expMeasure {r : ℝ} (hr : 0 < r) : ∫ x, x ∂(expMeasure r) = r⁻¹ := by
  simpa using integral_pow_expMeasure hr 1

/-- The second moment of the exponential law of rate `r > 0` is `2 / r ^ 2`. -/
theorem integral_sq_expMeasure {r : ℝ} (hr : 0 < r) :
    ∫ x, x ^ 2 ∂(expMeasure r) = 2 / r ^ 2 := by
  simpa using integral_pow_expMeasure hr 2

/-- The variance of the exponential law of rate `r > 0` is `r⁻¹ ^ 2`. -/
theorem variance_id_expMeasure {r : ℝ} (hr : 0 < r) : Var[id; expMeasure r] = r⁻¹ ^ 2 := by
  have := isProbabilityMeasure_expMeasure hr
  have hm : MemLp id 2 (expMeasure r) :=
    (memLp_two_iff_integrable_sq aestronglyMeasurable_id).2
      (by simpa using integrable_pow_expMeasure hr 2)
  rw [variance_eq_sub hm]
  simp only [id_eq, Pi.pow_apply]
  rw [integral_sq_expMeasure hr, integral_id_expMeasure hr]
  field_simp
  ring

/-! ### Characteristic function -/

section CharFun

open Complex

/-- The characteristic function of the exponential law of rate `r > 0`:
`E[exp(i u X)] = r / (r - i u)`. -/
theorem charFun_expMeasure {r : ℝ} (hr : 0 < r) (u : ℝ) :
    charFun (expMeasure r) u = r / (r - u * I) := by
  have hm : Measurable (gammaPDF 1 r) := by
    unfold gammaPDF
    exact (measurable_gammaPDFReal 1 r).ennreal_ofReal
  rw [charFun_apply, expMeasure, gammaMeasure,
    integral_withDensity_eq_integral_toReal_smul hm (ae_of_all _ fun _ => by simp [gammaPDF])]
  have h : ∀ x : ℝ, (gammaPDF 1 r x).toReal • cexp ((inner ℝ x u : ℝ) * I) =
      Set.indicator (Set.Ici 0) (fun x : ℝ => (r : ℂ) * cexp ((-r + u * I) * x)) x := by
    intro x
    by_cases hx : 0 ≤ x
    · rw [gammaPDF_of_nonneg hx, Set.indicator_of_mem (Set.mem_Ici.2 hx),
        ENNReal.toReal_ofReal (by positivity)]
      simp only [Real.rpow_zero, mul_one, Real.Gamma_one, div_one, Real.rpow_one, sub_self]
      rw [Complex.real_smul, ofReal_mul, ofReal_exp, mul_assoc, ← Complex.exp_add]
      congr 2
      simp [RCLike.inner_apply]
      ring
    · rw [gammaPDF_of_neg (not_le.1 hx), Set.indicator_of_notMem (by simpa using hx)]
      simp
  simp_rw [h]
  rw [integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi, integral_const_mul,
    integral_exp_mul_complex_Ioi (by simp [hr]) 0]
  have h1 : (r : ℂ) - u * I ≠ 0 := by
    intro h0
    have := congrArg Complex.re h0
    simp at this
    linarith
  have : -(r : ℂ) + u * I ≠ 0 := by
    intro h0
    apply h1
    linear_combination -h0
  simp
  field_simp
  ring

end CharFun

/-! ### Competing exponential clocks -/

/-- **Competing exponential clocks**: if `X ~ Exp(a)` and `Y ~ Exp(b)` are independent, the
first clock rings first with probability `a / (a + b)`; on the product law,
`P(X < Y) = a / (a + b)`. -/
theorem prod_expMeasure_real_lt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ((expMeasure a).prod (expMeasure b)).real {p : ℝ × ℝ | p.1 < p.2} = a / (a + b) := by
  have := isProbabilityMeasure_expMeasure ha
  have := isProbabilityMeasure_expMeasure hb
  have hS : MeasurableSet {p : ℝ × ℝ | p.1 < p.2} := measurableSet_lt measurable_fst measurable_snd
  have hsec : ∀ x : ℝ, Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 < p.2} = Set.Ioi x := fun _ ↦ rfl
  have htail : ∀ x : ℝ, (expMeasure b).real (Set.Ioi x) =
      1 - (if 0 ≤ x then 1 - exp (-(b * x)) else 0) := fun x ↦ by
    rw [← cdf_expMeasure_eq hb, cdf_eq_real, ← Set.compl_Iic, measureReal_compl measurableSet_Iic,
      probReal_univ]
  rw [measureReal_def, Measure.prod_apply hS, ← integral_toReal
    (measurable_measure_prodMk_left hS).aemeasurable (ae_of_all _ fun _ ↦ measure_lt_top _ _)]
  simp_rw [hsec, ← measureReal_def, htail]
  rw [integral_expMeasure_eq_setIntegral ha]
  rw [setIntegral_congr_fun measurableSet_Ioi (g := fun x ↦ a * exp ((-(a + b)) * x))
    fun x (hx : 0 < x) ↦ by
      simp only [hx.le, ↓reduceIte]
      rw [show -(a + b) * x = -(a * x) + -(b * x) by ring, exp_add]
      ring]
  rw [integral_const_mul, integral_exp_mul_Ioi (by linarith) 0]
  simp only [mul_zero, exp_zero]
  field_simp

/-- `P(X < Y) = a / (a + b)` for independent `X ~ Exp(a)`, `Y ~ Exp(b)` on any probability
space. -/
theorem measureReal_lt_of_hasLaw_expMeasure {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : Ω → ℝ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hX : HasLaw X (expMeasure a) μ) (hY : HasLaw Y (expMeasure b) μ) (hXY : IndepFun X Y μ) :
    μ.real {ω | X ω < Y ω} = a / (a + b) := by
  have hP := IndepFun.hasLaw_prod hX hY hXY
  have hS : MeasurableSet {p : ℝ × ℝ | p.1 < p.2} := measurableSet_lt measurable_fst measurable_snd
  rw [← prod_expMeasure_real_lt ha hb, ← hP.map_eq, measureReal_def, measureReal_def,
    Measure.map_apply_of_aemeasurable hP.aemeasurable hS]
  rfl

/-- The distribution function of an exponential law: if `X` has law `expMeasure r` with `r > 0`,
then `P(X ≤ x) = 1 - exp (-(r x))` for every `x ≥ 0`. -/
theorem measureReal_le_of_hasLaw_expMeasure {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {X : Ω → ℝ} {r x : ℝ} (hr : 0 < r) (hX : HasLaw X (expMeasure r) μ)
    (hx : 0 ≤ x) : μ.real {ω | X ω ≤ x} = 1 - exp (-(r * x)) := by
  have := isProbabilityMeasure_expMeasure hr
  rw [hX.measureReal_eq (p := fun y => y ≤ x) measurableSet_Iic,
    show {y : ℝ | y ≤ x} = Iic x from rfl, ← cdf_eq_real, cdf_expMeasure_eq hr, ite_eq_left hx]

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : Ω → ℝ} {r : ℝ}

/-- A random variable with exponential law of rate `r > 0` is integrable. -/
theorem HasLaw.integrable_of_expMeasure (hX : HasLaw X (expMeasure r) μ) (hr : 0 < r) :
    Integrable X μ :=
  hX.integrable (integrable_id_expMeasure hr)

/-- A random variable with exponential law of rate `r > 0` has mean `r⁻¹`. -/
theorem HasLaw.integral_eq_inv_of_expMeasure (hX : HasLaw X (expMeasure r) μ) (hr : 0 < r) :
    μ[X] = r⁻¹ := by
  rw [hX.integral_eq, integral_id_expMeasure hr]

/-- A random variable with exponential law of rate `r > 0` has variance `r⁻¹ ^ 2`. -/
theorem HasLaw.variance_eq_of_expMeasure (hX : HasLaw X (expMeasure r) μ) (hr : 0 < r) :
    Var[X; μ] = r⁻¹ ^ 2 := by
  rw [hX.variance_eq, variance_id_expMeasure hr]

end

end

end ProbabilityTheory
