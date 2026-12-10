/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.Hypoexponential
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
import MathlibExt.Probability.Distributions.ExponentialMoments
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Laplace transform of an exponential variable damped at a hypoexponential time

Let `V` be exponential of rate `1`, let `τ` be independent of `V` with the hypoexponential law of
positive pairwise distinct rates `u 0, …, u (n - 1)`, and let `r > 0`. Averaging
`E[e^{-θ V e^{-r τ}} | τ] = 1 / (1 + θ e^{-r τ})` over the hypoexponential density and
substituting `y = e^{-r x}` gives, for every `θ ≥ 0`,

$$\mathbb E\big[e^{-\theta V e^{-r \tau}}\big] = \sum_{i < n} \Big(\prod_{j < n,\ j \ne i}
\frac{u_j}{u_j - u_i}\Big)\, {}_2F_1\Big(1, \frac{u_i}{r}; 1 + \frac{u_i}{r}; -\theta\Big).$$

The Gauss hypergeometric function with these parameters is given by its Euler integral

$${}_2F_1(1, s; 1 + s; z) = s \int_0^1 \frac{x^{s-1}}{1 - z x}\, dx \qquad (s > 0,\ z < 1),$$

which is defined for all `θ ≥ 0`; for `|z| < 1` it is the hypergeometric series
`∑_n s / (s + n) z^n`, Mathlib's `ordinaryHypergeometric 1 s (1 + s) z`.

## Main definitions

* `ProbabilityTheory.euler2F1One s z`: the Euler integral `s ∫_0^1 x^{s-1} / (1 - z x) dx`.

## Main results

* `ProbabilityTheory.hasSum_euler2F1One`, `euler2F1One_eq_ordinaryHypergeometric`: the series
  for `|z| < 1`.
* `ProbabilityTheory.integral_exp_neg_mul_mul_exp_neg_mul`: the Laplace transform above.

## References

* R. Zhang, I. Bozic, "Accumulation of Oncogenic Mutations During Progression from Healthy
  Tissue to Cancer", *Bulletin of Mathematical Biology* 86(12) (2024), 142, Appendix A.1,
  Equation (A2), and Appendix A.2, Lemma 1 and Equation (A7),
  <https://doi.org/10.1007/s11538-024-01372-3>.
* NIST Digital Library of Mathematical Functions, §15.2 (the series) and §15.6.1 (Euler's
  integral).
-/

open MeasureTheory Finset Real

namespace ProbabilityTheory

@[expose] public section

noncomputable section

/-- **Euler integral of `₂F₁(1, s; 1 + s; z)`.** For real `s` and `z`,

$$\mathrm{euler2F1One}(s, z) = s \int_0^1 \frac{x^{s-1}}{1 - z x}\, dx.$$

For `s > 0` and `z < 1` the integral converges and this is the Gauss hypergeometric function
`₂F₁(1, s; 1 + s; z)` (Euler's integral representation, NIST DLMF 15.6.1 with `a = 1`, `b = s`,
`c = 1 + s`), its analytic continuation to `z ≤ -1` included. For `|z| < 1` it equals the series
`∑_n s / (s + n) z^n` (`ProbabilityTheory.hasSum_euler2F1One`), which is Mathlib's
`ordinaryHypergeometric 1 s (1 + s) z` (`ProbabilityTheory.euler2F1One_eq_ordinaryHypergeometric`).
The definition uses the interval integral over `(0, 1]` and Lean's conventions `x ^ (s - 1)` for
real powers and `a / 0 = 0`, and is evaluated for every real `s` and `z`. -/
def euler2F1One (s z : ℝ) : ℝ :=
  s * ∫ x in (0 : ℝ)..1, x ^ (s - 1) / (1 - z * x)

private lemma ascPochhammer_mul (s : ℝ) (n : ℕ) :
    (ascPochhammer ℝ n).eval s * (s + n) = s * (ascPochhammer ℝ n).eval (1 + s) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]
    push_cast
    linear_combination (s + n + 1) * ih

/-- **The hypergeometric series of `₂F₁(1, s; 1 + s; z)`.** For `s > 0` and `|z| < 1`,

$$s \int_0^1 \frac{x^{s-1}}{1 - z x}\, dx = \sum_{n = 0}^{\infty} \frac{s}{s + n} z^n.$$ -/
theorem hasSum_euler2F1One {s z : ℝ} (hs : 0 < s) (hz : |z| < 1) :
    HasSum (fun n : ℕ ↦ s / (s + n) * z ^ n) (euler2F1One s z) := by
  set F : ℕ → ℝ → ℝ := fun n x ↦ z ^ n * x ^ (s - 1 + n) with hFdef
  have hexp : ∀ n : ℕ, -1 < s - 1 + n := fun n ↦ by
    have := n.cast_nonneg (α := ℝ)
    linarith
  have hpow : ∀ n : ℕ, ∫ x in Set.Ioc (0 : ℝ) 1, x ^ (s - 1 + n) = 1 / (s + n) := by
    intro n
    rw [← intervalIntegral.integral_of_le zero_le_one, integral_rpow (Or.inl (hexp n)),
      one_rpow, zero_rpow (by linarith [hexp n])]
    ring_nf
  have hFint : ∀ n, Integrable (F n) (volume.restrict (Set.Ioc 0 1)) := fun n ↦
    ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (hexp n)).1).const_mul _
  have hFn : ∀ n : ℕ, ∫ x in Set.Ioc (0 : ℝ) 1, F n x = z ^ n / (s + n) := by
    intro n
    rw [integral_const_mul, hpow]
    ring
  have hnorm : ∀ n : ℕ, ∫ x in Set.Ioc (0 : ℝ) 1, ‖F n x‖ = |z| ^ n / (s + n) := by
    intro n
    rw [setIntegral_congr_fun measurableSet_Ioc (g := fun x ↦ |z| ^ n * x ^ (s - 1 + n))
      fun x hx ↦ by
        simp only [hFdef, norm_mul, norm_pow, Real.norm_eq_abs]
        rw [abs_of_nonneg (rpow_nonneg hx.1.le _)]]
    rw [integral_const_mul, hpow]
    ring
  have hsum : Summable fun n ↦ ∫ x in Set.Ioc (0 : ℝ) 1, ‖F n x‖ := by
    simp_rw [hnorm]
    refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
      ((summable_geometric_of_lt_one (abs_nonneg z) hz).div_const s)
    exact div_le_div_of_nonneg_left (by positivity) hs (by linarith [n.cast_nonneg (α := ℝ)])
  have key := integral_tsum_of_summable_integral_norm hFint hsum
  have htsum : ∀ x ∈ Set.Ioc (0 : ℝ) 1, ∑' n, F n x = x ^ (s - 1) / (1 - z * x) := by
    intro x hx
    have hzx : |z * x| < 1 := by
      rw [abs_mul, abs_of_pos hx.1]
      nlinarith [abs_nonneg z, hx.2]
    have hF : ∀ n : ℕ, F n x = x ^ (s - 1) * (z * x) ^ n := by
      intro n
      simp only [hFdef]
      rw [rpow_add hx.1, rpow_natCast, mul_pow]
      ring
    simp_rw [hF]
    rw [tsum_mul_left, (hasSum_geometric_of_abs_lt_one hzx).tsum_eq, div_eq_mul_inv]
  have hsum' : Summable fun n ↦ ∫ x in Set.Ioc (0 : ℝ) 1, F n x :=
    Summable.of_norm_bounded hsum fun n ↦ norm_integral_le_integral_norm _
  have h := hsum'.hasSum
  rw [key, setIntegral_congr_fun measurableSet_Ioc htsum] at h
  simp_rw [hFn] at h
  have h' := h.mul_left s
  rw [euler2F1One, intervalIntegral.integral_of_le zero_le_one]
  convert h' using 1
  funext n
  ring

/-- **The Euler integral is Mathlib's hypergeometric function inside the unit disc.** For `s > 0`
and `|z| < 1`, `euler2F1One s z = ₂F₁(1, s; 1 + s; z)`, where the right side is Mathlib's
`ordinaryHypergeometric 1 s (1 + s) z`, the sum of the series
`∑_n (1)_n (s)_n / ((1 + s)_n n!) z^n`. -/
theorem euler2F1One_eq_ordinaryHypergeometric {s z : ℝ} (hs : 0 < s) (hz : |z| < 1) :
    euler2F1One s z = ordinaryHypergeometric 1 s (1 + s) z := by
  rw [ordinaryHypergeometric_eq_tsum]
  refine (hasSum_euler2F1One hs hz).tsum_eq.symm.trans (tsum_congr fun n ↦ ?_)
  rw [ascPochhammer_eval_one, smul_eq_mul]
  have h1 := ascPochhammer_mul s n
  have h2 : 0 < (ascPochhammer ℝ n).eval (1 + s) := ascPochhammer_pos n (1 + s) (by linarith)
  have h3 : (n.factorial : ℝ) ≠ 0 := by positivity
  have h4 : 0 < s + n := by positivity
  field_simp
  linear_combination (-z ^ n) * h1

/-- `u ∫_{(0, ∞)} e^{-u x} / (1 + θ e^{-r x}) dx = ₂F₁(1, u / r; 1 + u / r; -θ)`, by the
substitution `y = e^{-r x}`. -/
private lemma mul_integral_exp_div_eq_euler2F1One (u θ : ℝ) {r : ℝ} (hr : 0 < r) :
    u * ∫ x in Set.Ioi 0, exp (-(u * x)) / (1 + θ * exp (-(r * x))) =
      euler2F1One (u / r) (-θ) := by
  set s := u / r with hs
  have himg : (fun y : ℝ ↦ exp (-(r * y))) '' Set.Ioi 0 = Set.Ioo 0 1 := by
    ext x
    simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Ioo]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨exp_pos _, by rw [← exp_zero]; exact exp_lt_exp.2 (by nlinarith)⟩
    · rintro ⟨hx0, hx1⟩
      refine ⟨-log x / r, div_pos (neg_pos.2 (log_neg hx0 hx1)) hr, ?_⟩
      rw [mul_div_cancel₀ _ hr.ne', neg_neg, exp_log hx0]
  have hderiv : ∀ y ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt (fun y ↦ exp (-(r * y)))
      (-(r * exp (-(r * y)))) (Set.Ioi 0) y := fun y _ ↦ by
    have h : HasDerivAt (fun y ↦ exp (-(r * y))) (exp (-(r * y)) * (-(r * 1))) y :=
      ((hasDerivAt_id y).const_mul r).neg.exp
    convert h.hasDerivWithinAt using 1
    ring
  have hinj : Set.InjOn (fun y : ℝ ↦ exp (-(r * y))) (Set.Ioi 0) := fun a _ b _ h ↦
    mul_left_cancel₀ hr.ne' (neg_inj.1 (exp_injective h))
  have hcv := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj
    (fun x ↦ x ^ (s - 1) / (1 + θ * x))
  rw [himg] at hcv
  have hpt : ∀ y ∈ Set.Ioi (0 : ℝ), |-(r * exp (-(r * y)))| •
      (exp (-(r * y)) ^ (s - 1) / (1 + θ * exp (-(r * y)))) =
      r * (exp (-(u * y)) / (1 + θ * exp (-(r * y)))) := by
    intro y _
    rw [smul_eq_mul, abs_neg, abs_of_pos (by positivity), ← Real.exp_mul]
    have he : exp (-(r * y)) * exp (-(r * y) * (s - 1)) = exp (-(u * y)) := by
      rw [← exp_add, hs]
      congr 1
      field_simp
      ring
    rw [← he]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul] at hcv
  rw [euler2F1One, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  simp_rw [neg_mul, sub_neg_eq_add]
  rw [hcv, hs, ← mul_assoc, div_mul_cancel₀ _ hr.ne']

/-- **Laplace transform of an exponential variable damped at a hypoexponential time.** Let `V`
have the exponential law of rate `1`, so that `E[e^{-θ V}] = 1 / (1 + θ)` for `θ ≥ 0`, let `τ`
have the hypoexponential law with positive pairwise distinct rates `u 0, …, u (n - 1)`
(`n ≥ 1`), let `V` and `τ` be independent, and let `r > 0`. Then for every `θ ≥ 0` the variable
`X = V e^{-r τ}` satisfies

$$\mathbb E\big[e^{-\theta X}\big] = \sum_{i < n} \Big(\prod_{j < n,\ j \ne i}
\frac{u_j}{u_j - u_i}\Big)\, {}_2F_1\Big(1, \frac{u_i}{r}; 1 + \frac{u_i}{r}; -\theta\Big),$$

where `₂F₁(1, s; 1 + s; z) = euler2F1One s z` is given by its Euler integral, which is
Mathlib's `ordinaryHypergeometric 1 s (1 + s) z` for `|z| < 1`
(`ProbabilityTheory.euler2F1One_eq_ordinaryHypergeometric`).

Source: R. Zhang, I. Bozic, *Bulletin of Mathematical Biology* 86(12) (2024), 142, Appendix A.1,
Equation (A2) (`E[e^{-θ V}] = 1 / (1 + θ)`), and Appendix A.2, Equation (A7) (with `n = k + 1`
and `r = λ_{k+1}`). -/
theorem integral_exp_neg_mul_mul_exp_neg_mul {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {V τ : Ω → ℝ} {u : ℕ → ℝ} {n : ℕ}
    (hu : ∀ i < n, 0 < u i) (hinj : Set.InjOn u (range n : Set ℕ))
    (hV : HasLaw V (expMeasure 1) P) (hτ : HasLaw τ (hypoexpMeasure u n) P)
    (hVτ : IndepFun V τ P) {r θ : ℝ} (hr : 0 < r) (hθ : 0 ≤ θ) :
    ∫ ω, exp (-(θ * (V ω * exp (-(r * τ ω))))) ∂P =
      ∑ i ∈ range n, hypoexpCoeff u n i * euler2F1One (u i / r) (-θ) := by
  have := isProbabilityMeasure_expMeasure one_pos
  have : IsProbabilityMeasure (hypoexpMeasure u n) := hτ.isProbabilityMeasure_iff.1 ‹_›
  have hV0 : ∀ᵐ ω ∂P, 0 ≤ V ω := by
    have h := hV.measure_eq (p := fun x ↦ x < 0) measurableSet_Iio
    rw [show {x : ℝ | x < 0} = Set.Iio 0 from rfl, expMeasure, gammaMeasure,
      withDensity_apply _ measurableSet_Iio, lintegral_gammaPDF_of_nonpos le_rfl] at h
    rw [ae_iff]
    simpa only [not_le] using h
  set F : ℝ × ℝ → ℝ := fun z ↦ exp (-(θ * (max z.1 0 * exp (-(r * z.2))))) with hFdef
  have hF : Continuous F := by fun_prop
  have h1 : ∫ ω, exp (-(θ * (V ω * exp (-(r * τ ω))))) ∂P =
      ∫ ω, (F ∘ fun ω ↦ (V ω, τ ω)) ω ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [hV0] with ω hω
    simp [hFdef, max_eq_left hω]
  rw [h1, (hVτ.hasLaw_prod hV hτ).integral_comp hF.aestronglyMeasurable]
  have hFb : Integrable F ((expMeasure 1).prod (hypoexpMeasure u n)) := by
    refine Integrable.of_bound hF.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    refine exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hθ (mul_nonneg (le_max_right _ _)
      (exp_pos _).le)))
  rw [integral_prod_symm F hFb]
  have hinner : ∀ y, ∫ x, F (x, y) ∂expMeasure 1 = 1 / (1 + θ * exp (-(r * y))) := by
    intro y
    have ha : 0 ≤ θ * exp (-(r * y)) := by positivity
    rw [integral_expMeasure_eq_setIntegral one_pos,
      setIntegral_congr_fun measurableSet_Ioi
        (g := fun x ↦ exp ((-(1 + θ * exp (-(r * y)))) * x)) fun x hx ↦ by
          simp only [hFdef, max_eq_left (le_of_lt (Set.mem_Ioi.1 hx)), one_mul, ← exp_add]
          congr 1
          ring,
      integral_exp_mul_Ioi (by linarith) 0]
    simp only [mul_zero, exp_zero]
    field_simp
  simp_rw [hinner]
  rw [integral_hypoexpMeasure_eq u (fun i hi ↦ (hu i hi).le) hinj]
  simp_rw [sum_mul]
  rw [integral_finsetSum _ fun i hi ↦ ?_]
  · refine sum_congr rfl fun i hi ↦ ?_
    rw [← mul_integral_exp_div_eq_euler2F1One (u i) θ hr,
      ← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    ring
  · have hui := hu i (mem_range.1 hi)
    refine Integrable.mono' ((exp_neg_integrableOn_Ioi 0 hui).const_mul
      |hypoexpCoeff u n i * u i|) (by fun_prop) (Filter.Eventually.of_forall fun x ↦ ?_)
    have hd : 1 ≤ 1 + θ * exp (-(r * x)) := by
      have : 0 ≤ θ * exp (-(r * x)) := by positivity
      linarith
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (exp_pos _),
      abs_of_pos (by positivity : (0 : ℝ) < 1 / (1 + θ * exp (-(r * x)))), neg_mul]
    calc |hypoexpCoeff u n i * u i| * exp (-(u i * x)) * (1 / (1 + θ * exp (-(r * x))))
        ≤ |hypoexpCoeff u n i * u i| * exp (-(u i * x)) * 1 := by
          gcongr
          exact div_le_one_of_le₀ hd (by positivity)
      _ = _ := by ring

end

end

end ProbabilityTheory
