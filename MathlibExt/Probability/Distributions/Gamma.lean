/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Probability.Moments.ComplexMGF
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.Moments.IntegrableExpMul
public import Mathlib.RingTheory.Polynomial.Pochhammer
import MathlibExt.Analysis.SpecialFunctions.Gamma.AscPochhammer

open MeasureTheory Set Filter Topology

open scoped ENNReal NNReal

namespace ProbabilityTheory

@[expose] public section

noncomputable section

lemma toReal_gammaPDF {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (x : ℝ) :
    (gammaPDF a r x).toReal = gammaPDFReal a r x := by
  rw [gammaPDF, ENNReal.toReal_ofReal (gammaPDFReal_nonneg ha hr x)]

lemma measurable_gammaPDF (a r : ℝ) : Measurable (gammaPDF a r) :=
  Measurable.ennreal_ofReal (measurable_gammaPDFReal a r)

lemma gammaPDF_lt_top (a r x : ℝ) : gammaPDF a r x < ∞ := by
  simp [gammaPDF]

lemma integral_gammaMeasure_eq_integral_smul {a r : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) :
    ∫ x, f x ∂(gammaMeasure a r)
      = ∫ x, (gammaPDF a r x).toReal • f x ∂volume := by
  rw [gammaMeasure,
    integral_withDensity_eq_integral_toReal_smul (measurable_gammaPDF a r)
      (ae_of_all _ fun _ => gammaPDF_lt_top a r _)]

theorem integrable_gammaMeasure_iff {a r : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {g : ℝ → E} :
    Integrable g (gammaMeasure a r)
      ↔ Integrable (fun x => (gammaPDF a r x).toReal • g x) volume := by
  rw [gammaMeasure]
  exact (integrable_withDensity_iff_integrable_smul' (measurable_gammaPDF a r)
    (ae_of_all _ fun _ => gammaPDF_lt_top a r _))

/-- **Integrability of the scaled gamma integrand.** For real numbers $a > 0$ and $s > 0$, the
function $x \mapsto x^{a-1} e^{-sx}$ is Lebesgue integrable on the open half-line $(0, \infty)$.

This generalizes the convergence of the integral $\int_0^\infty x^{a-1} e^{-x} \, dx$ defining
$\Gamma(a)$, which is the case $s = 1$. -/
theorem integrableOn_rpow_mul_exp_neg_mul_Ioi {a s : ℝ} (ha : 0 < a)
    (hs : 0 < s) :
    IntegrableOn (fun x : ℝ => x ^ (a - 1) * Real.exp (-(s * x))) (Ioi 0) := by
  have hbase : IntegrableOn (fun y : ℝ => y ^ (a - 1) * Real.exp (-y)) (Ioi 0) := by
    have h := Real.GammaIntegral_convergent ha
    refine h.congr_fun (fun x _ => ?_) measurableSet_Ioi
    rw [mul_comm]
  have hcomp : IntegrableOn (fun x : ℝ => (s * x) ^ (a - 1) * Real.exp (-(s * x)))
      (Ioi 0) := by
    have hiff := integrableOn_Ioi_comp_mul_left_iff
      (fun y : ℝ => y ^ (a - 1) * Real.exp (-y)) (0 : ℝ) hs
    simp only [mul_zero] at hiff
    exact hiff.mpr hbase
  have hfactor : ∀ x : ℝ, 0 < x →
      x ^ (a - 1) * Real.exp (-(s * x))
        = (s ^ (a - 1))⁻¹ * ((s * x) ^ (a - 1) * Real.exp (-(s * x))) := by
    intro x hx
    have hmul : (s * x) ^ (a - 1) = s ^ (a - 1) * x ^ (a - 1) :=
      Real.mul_rpow hs.le hx.le
    have hs0 : s ^ (a - 1) ≠ 0 := (Real.rpow_pos_of_pos hs _).ne'
    field_simp
    rw [hmul]
    ring
  have hconst : IntegrableOn
      (fun x : ℝ => (s ^ (a - 1))⁻¹ * ((s * x) ^ (a - 1) * Real.exp (-(s * x))))
      (Ioi 0) :=
    hcomp.const_mul _
  refine hconst.congr_fun (fun x hx => ?_) measurableSet_Ioi
  exact (hfactor x hx).symm

/- Generic Gamma moments and integrals (moved here from the negative
binomial development, which uses them for the Gamma–Poisson mixture). -/

/-- `Γ(a + k) = a⁽ᵏ⁾ Γ(a)` for `a > 0`. -/
lemma Gamma_add_nat_eq {a : ℝ} (ha : 0 < a) (k : ℕ) :
    Real.Gamma (a + k) = (ascPochhammer ℝ k).eval a * Real.Gamma a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one (by positivity), ih,
      ascPochhammer_succ_eval]
    ring

/-- `rᵏ r^(a - 1) = r^(a + k - 1)` for `r ≥ 0` and `a > 0`. -/
lemma pow_mul_rpow_sub_one {r a : ℝ} (hr : 0 ≤ r) (ha : 0 < a) (k : ℕ) :
    r ^ k * r ^ (a - 1) = r ^ (a + k - 1) := by
  rcases hr.eq_or_lt with rfl | hr
  · rcases k with _ | k
    · simp
    · rw [zero_pow (Nat.succ_ne_zero k), zero_mul, Real.zero_rpow]
      push_cast
      linarith
  · rw [← Real.rpow_natCast, ← Real.rpow_add hr]
    ring_nf

/-- The Gamma law is concentrated on `[0, ∞)`. -/
theorem ae_nonneg_gammaMeasure (a b : ℝ) : ∀ᵐ x ∂gammaMeasure a b, 0 ≤ x := by
  rw [gammaMeasure, ae_withDensity_iff (measurable_gammaPDF a b)]
  refine ae_of_all _ fun x hx => ?_
  by_contra h
  exact hx (by simp [gammaPDF, gammaPDFReal, h])

/-- The Gamma density times `x ^ k e^{-c x}` is the indicator of `[0, ∞)` of an explicit
function. -/
private lemma gammaPDF_smul_eq_indicator {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (k : ℕ) (x : ℝ) :
    (gammaPDF a b x).toReal • (x ^ k * Real.exp (-(c * x))) =
      Set.indicator (Set.Ici 0)
        (fun x => b ^ a / Real.Gamma a * x ^ (a - 1) * Real.exp (-(b * x)) * (x ^ k * Real.exp (-(c * x)))) x := by
  rw [toReal_gammaPDF ha hb, smul_eq_mul, gammaPDFReal, Set.indicator]
  by_cases hx : 0 ≤ x <;> simp [hx]

/-- On `(0, ∞)` the integrand is `bᵃ / Γ(a) · x^(a + k - 1) e^{-(b + c) x}`. -/
private lemma gamma_integrand_eq {a b c x : ℝ} (ha : 0 < a) (hx : 0 < x) (k : ℕ) :
    b ^ a / Real.Gamma a * x ^ (a - 1) * Real.exp (-(b * x)) * (x ^ k * Real.exp (-(c * x))) =
      b ^ a / Real.Gamma a * (x ^ ((a + k) - 1) * Real.exp (-((b + c) * x))) := by
  rw [← pow_mul_rpow_sub_one hx.le ha k,
    show -((b + c) * x) = -(b * x) + -(c * x) by ring, Real.exp_add]
  ring

/-- For `a, b > 0` and `b + c > 0`, `x ↦ x ^ k e^{-c x}` is integrable for
`Gamma(a, b)`. The convergence condition is `0 < b + c`, so `c` may be
negative as long as it does not cancel the rate. -/
theorem integrable_pow_mul_exp_neg_mul_gammaMeasure {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hbc : 0 < b + c) (k : ℕ) :
    Integrable (fun x => x ^ k * Real.exp (-(c * x))) (gammaMeasure a b) := by
  rw [integrable_gammaMeasure_iff, funext (gammaPDF_smul_eq_indicator ha hb k),
    integrable_indicator_iff measurableSet_Ici, integrableOn_Ici_iff_integrableOn_Ioi]
  have h := (integrableOn_rpow_mul_exp_neg_mul_Ioi (a := a + k) (s := b + c) (by positivity)
    hbc).const_mul (b ^ a / Real.Gamma a)
  exact IntegrableOn.congr_fun h (fun x hx => (gamma_integrand_eq ha hx k).symm)
    measurableSet_Ioi

/-- **Gamma integrals.** For shape `a > 0`, rate `b > 0` and `b + c > 0`,
`∫ x ^ k e^{-c x} dGamma(a, b) = a⁽ᵏ⁾ bᵃ / (b + c) ^ (a + k)`. The convergence
condition is `0 < b + c`, so `c` may be negative as long as it does not
cancel the rate. -/
theorem integral_pow_mul_exp_neg_mul_gammaMeasure {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hbc : 0 < b + c) (k : ℕ) :
    ∫ x, x ^ k * Real.exp (-(c * x)) ∂gammaMeasure a b =
      (ascPochhammer ℝ k).eval a * b ^ a / (b + c) ^ (a + k) := by
  rw [integral_gammaMeasure_eq_integral_smul, funext (gammaPDF_smul_eq_indicator ha hb k),
    integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
    setIntegral_congr_fun measurableSet_Ioi (fun x hx => gamma_integrand_eq ha hx k),
    integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi (by positivity) hbc,
    Real.Gamma_add_nat_eq k (fun j _ => by positivity), Real.div_rpow zero_le_one hbc.le, Real.one_rpow]
  have hG : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have : (b + c) ^ (a + k) ≠ 0 := (Real.rpow_pos_of_pos hbc _).ne'
  field_simp

/-- **Exponential moments of the gamma distribution.** Let $a > 0$ and $r > 0$. For every real
$t < r$, the function $x \mapsto e^{tx}$ is integrable with respect to the gamma distribution with
shape $a$ and rate $r$. -/
theorem integrable_exp_mul_gammaMeasure {a r t : ℝ} (ha : 0 < a) (hr : 0 < r)
    (ht : t < r) :
    Integrable (fun x : ℝ => Real.exp (t * x)) (gammaMeasure a r) := by
  have h := integrable_pow_mul_exp_neg_mul_gammaMeasure (c := -t) ha hr (by linarith) 0
  simpa only [pow_zero, one_mul, neg_mul, neg_neg] using h

/-- **Moment generating function of the gamma distribution.** Let $a > 0$ and $r > 0$, and let
$X$ have the gamma distribution with shape $a$ and rate $r$. For every real $t < r$, the moment
generating function of $X$ at $t$ is $\mathbb{E}[e^{tX}] = \left(\frac{r}{r - t}\right)^a$. -/
theorem mgf_gammaMeasure_of_lt {a r t : ℝ} (ha : 0 < a) (hr : 0 < r)
    (ht : t < r) :
    mgf id (gammaMeasure a r) t = (r / (r - t)) ^ a := by
  have h := integral_pow_mul_exp_neg_mul_gammaMeasure (c := -t) ha hr (by linarith) 0
  simp only [pow_zero, one_mul, neg_mul, neg_neg, ascPochhammer_zero, Polynomial.eval_one,
    Nat.cast_zero, add_zero] at h
  rw [mgf, Real.div_rpow hr.le (sub_pos.mpr ht).le, sub_eq_add_neg]
  exact h

/-- **Half-line of exponential integrability for the gamma distribution.** Let $a > 0$ and
$r > 0$, and let $S$ be the set of real $t$ such that $x \mapsto e^{tx}$ is integrable with respect
to the gamma distribution with shape $a$ and rate $r$. Then the half-line $(-\infty, r)$ is
contained in $S$. -/
theorem Iio_subset_integrableExpSet_gammaMeasure {a r : ℝ} (ha : 0 < a)
    (hr : 0 < r) :
    Iio r ⊆ integrableExpSet id (gammaMeasure a r) := by
  intro t ht
  simp only [mem_Iio] at ht
  simp only [integrableExpSet, mem_ofPred_eq, id_eq]
  exact integrable_exp_mul_gammaMeasure ha hr ht

/-- **A neighbourhood of zero of exponential integrability for the gamma distribution.** Let
$a > 0$, $r > 0$ and $0 < \varepsilon < r$, and let $S$ be the set of real $t$ such that
$x \mapsto e^{tx}$ is integrable with respect to the gamma distribution with shape $a$ and rate
$r$. Then the interval $(-\varepsilon, \varepsilon)$ is contained in the interior of $S$.

This is the form of hypothesis used to identify a distribution from its moment generating
function on such an interval. -/
theorem Ioo_subset_interior_integrableExpSet_gammaMeasure {a r ε : ℝ}
    (ha : 0 < a) (hr : 0 < r) (hε : 0 < ε) (hεr : ε < r) :
    Ioo (-ε) ε ⊆ interior (integrableExpSet id (gammaMeasure a r)) := by
  have _ : 0 < ε := hε
  have hIio := isOpen_Iio.subset_interior_iff.mpr
    (Iio_subset_integrableExpSet_gammaMeasure ha hr (r := r))
  intro t ht
  simp only [mem_Ioo] at ht
  apply hIio
  simp only [mem_Iio]
  linarith

-- The mean and second moment of `Gamma(a, b)` follow from the general
-- integral theorem `integral_pow_mul_exp_neg_mul_gammaMeasure` at `c = 0`;
-- only the integrability statements are recorded here.

/-- `x ↦ x` is integrable for `Gamma(a, b)`. -/
theorem integrable_id_gammaMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Integrable id (gammaMeasure a b) := by
  have h := integrable_pow_mul_exp_neg_mul_gammaMeasure (c := 0) ha hb (by linarith) 1
  simp only [pow_one, zero_mul, neg_zero, Real.exp_zero, mul_one] at h
  exact h

/-- `x ↦ x²` is integrable for `Gamma(a, b)`. -/
theorem integrable_sq_gammaMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Integrable (fun x => x ^ 2) (gammaMeasure a b) := by
  have h := integrable_pow_mul_exp_neg_mul_gammaMeasure (c := 0) ha hb (by linarith) 2
  simp only [zero_mul, neg_zero, Real.exp_zero, mul_one] at h
  exact h

theorem not_integrable_exp_mul_gammaMeasure {a r t : ℝ} (ha : 0 < a) (hr : 0 < r)
    (ht : r ≤ t) : ¬ Integrable (fun x : ℝ => Real.exp (t * x)) (gammaMeasure a r) := by
  intro h
  rw [integrable_gammaMeasure_iff] at h
  have hon : IntegrableOn (fun x : ℝ => x ^ (a - 1)) (Ioi 1) := by
    refine Integrable.mono' ((h.integrableOn (s := Ioi 1)).const_mul (r ^ a / Real.Gamma a)⁻¹)
      (by fun_prop) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun x hx => ?_)
    have hx0 : 0 < x := lt_trans one_pos hx
    rw [toReal_gammaPDF ha hr, gammaPDFReal, ite_eq_left hx0.le, smul_eq_mul,
      Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _)]
    have he : 1 ≤ Real.exp (-(r * x)) * Real.exp (t * x) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith)
    have hxa : 0 ≤ x ^ (a - 1) := Real.rpow_nonneg hx0.le _
    calc x ^ (a - 1) ≤ x ^ (a - 1) * (Real.exp (-(r * x)) * Real.exp (t * x)) :=
          le_mul_of_one_le_right hxa he
      _ = (r ^ a / Real.Gamma a)⁻¹ *
          (r ^ a / Real.Gamma a * x ^ (a - 1) * Real.exp (-(r * x)) * Real.exp (t * x)) := by
          field_simp
  have := (integrableOn_Ioi_rpow_iff one_pos).1 hon
  linarith

/-- The exponential moment `E[exp (t X)]` of a gamma `(a, r)` law is finite exactly for
`t < r`. -/
theorem integrableExpSet_gammaMeasure {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    integrableExpSet id (gammaMeasure a r) = Iio r := by
  ext t
  refine ⟨fun h => ?_, fun h => Iio_subset_integrableExpSet_gammaMeasure ha hr h⟩
  by_contra h'
  exact not_integrable_exp_mul_gammaMeasure ha hr (not_lt.1 h') h

/-- MGF uniqueness for gamma laws: a real probability law whose MGF equals the gamma `(a, r)`
MGF as a function on all of `ℝ` (both vanish where the exponential moment is infinite) is that
gamma law. -/
theorem eq_gammaMeasure_of_mgf_eq {a r : ℝ} (ha : 0 < a) (hr : 0 < r) {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (h : mgf id ν = mgf id (gammaMeasure a r)) :
    ν = gammaMeasure a r := by
  have := isProbabilityMeasure_gammaMeasure ha hr
  have hS : integrableExpSet id ν = Iio r := by
    rw [integrableExpSet_eq_of_mgf h, integrableExpSet_gammaMeasure ha hr]
  apply Measure.ext_of_complexMGF_id_eq
  funext z
  by_cases hz : z.re < r
  · exact eqOn_complexMGF_of_mgf h (by rw [hS, interior_Iio]; exact hz)
  · rw [complexMGF_undef aemeasurable_id, complexMGF_undef aemeasurable_id]
    · exact not_integrable_exp_mul_gammaMeasure ha hr (not_lt.1 hz)
    · intro hi
      have : z.re ∈ integrableExpSet id ν := hi
      rw [hS] at this
      exact hz this

end

end

end ProbabilityTheory
