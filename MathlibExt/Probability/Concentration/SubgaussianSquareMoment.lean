/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Moments.SubGaussian
import MathlibExt.Probability.Distributions.ChiSquare

/-!
# Exponential moments of squares of sub-Gaussian variables

On a probability space, if `X` is sub-Gaussian with variance proxy `c`, then for `s ≥ 0`
with `2 * s * c < 1`, `exp (s * X ^ 2)` is integrable and its expectation is at most
`1 / √(1 - 2 * s * c)`. The proof averages the MGF bound over a standard Gaussian using Tonelli.

For `m ≥ 1` independent samples with a common probability law and a measurable score in
`[0, 1]`, the population mean minus the empirical mean is sub-Gaussian with proxy `1 / (4 * m)`.
At `s = 2 * (m - 1)` its squared exponential is integrable and its expectation is at most `√m`.

## References

* D. Hsu, S. M. Kakade and T. Zhang, *A tail inequality for quadratic forms of subgaussian random
  vectors*, Electronic Communications in Probability 17 (2012), 1–6,
  <https://doi.org/10.1214/ECP.v17-2079>; with one coordinate, Remark 2 of arXiv:1110.2842 (p. 3)
  gives `E[exp (s X²)] ≤ E[exp (s c g²)]` for a standard Gaussian `g`, and the proof of its Lemma 1
  (p. 5) evaluates that integral as `1 / √(1 - 2 s c)`.
* Wassily Hoeffding, *Probability Inequalities for Sums of Bounded Random Variables*,
  Journal of the American Statistical Association 58(301) (1963), 13–30, for the bound on the
  moment-generating function of a bounded variable.
* S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From Theory to
  Algorithms*, Cambridge University Press (2014): Hoeffding's lemma, Lemma B.7 (p. 426), and the
  proof of Theorem 31.1 (pp. 416–417), which bounds the same exponential moment by `m`.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Exponential moment of the square of a sub-Gaussian variable.** Let `μ` be a probability
measure and `X` a real function with a sub-Gaussian moment-generating function with parameter
`c ≥ 0` (`HasSubgaussianMGF`): for every real `t`, `exp (t X)` is integrable and its expectation
is at most `exp (c t² / 2)`. Then for every real `s ≥ 0` with `2 s c < 1`, `exp (s X²)` is
integrable and its expectation is at most `1 / √(1 - 2 s c)`.

The range includes `s = 0` and `c = 0`. The proof writes `exp (s y²)` as the expectation of
`exp (√(2 s) y g)` for a standard Gaussian `g`, exchanges the two expectations by Tonelli's
theorem, applies the sub-Gaussian bound at `t = √(2 s) g`, and evaluates the Gaussian integral
`E[exp (s c g²)] = 1 / √(1 - 2 s c)`.

Source: D. Hsu, S. M. Kakade and T. Zhang, *A tail inequality for quadratic forms of subgaussian
random vectors*, Electronic Communications in Probability 17 (2012): with one coordinate, Remark 2
of arXiv:1110.2842 (p. 3) gives `E[exp (s X²)] ≤ E[exp (s c g²)]` by this proof, and the proof of
its Lemma 1 (p. 5) evaluates the Gaussian integral. -/
theorem HasSubgaussianMGF.integral_exp_sq_le {X : Ω → ℝ} {c : ℝ≥0}
    (hX : HasSubgaussianMGF X c μ) {s : ℝ} (hs : 0 ≤ s) (hsc : 2 * s * (c : ℝ) < 1) :
    Integrable (fun ω ↦ Real.exp (s * X ω ^ 2)) μ ∧
      (∫ ω, Real.exp (s * X ω ^ 2) ∂μ) ≤ 1 / Real.sqrt (1 - 2 * s * (c : ℝ)) := by
  let γ := gaussianReal 0 1
  let Y := hX.aemeasurable.mk X
  have hY : Measurable Y := hX.aemeasurable.measurable_mk
  have hXY : X =ᵐ[μ] Y := hX.aemeasurable.ae_eq_mk
  have hsub := hX.congr hXY
  have hsqrt := Real.sq_sqrt (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hs)
  -- The Gaussian MGF writes each squared exponential as a nonnegative integral.
  have hgauss (y : ℝ) :
      (∫⁻ g, ENNReal.ofReal (Real.exp ((Real.sqrt (2 * s) * y) * g)) ∂γ) =
        ENNReal.ofReal (Real.exp (s * y ^ 2)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal
      (integrable_exp_mul_gaussianReal (Real.sqrt (2 * s) * y))
      (ae_of_all _ fun _ ↦ Real.exp_nonneg _)]
    change ENNReal.ofReal (mgf id γ (Real.sqrt (2 * s) * y)) = _
    rw [mgf_id_gaussianReal]
    dsimp only
    simp only [zero_mul, zero_add, NNReal.coe_one, one_mul, mul_pow, hsqrt]
    congr 2
    ring
  -- Work with extended nonnegative integrals until finiteness has been proved.
  have hbound : (∫⁻ ω, ENNReal.ofReal (Real.exp (s * Y ω ^ 2)) ∂μ) ≤
      ENNReal.ofReal (1 / Real.sqrt (1 - 2 * s * (c : ℝ))) := calc
    _ = ∫⁻ ω, ∫⁻ g, ENNReal.ofReal (Real.exp ((Real.sqrt (2 * s) * g) * Y ω)) ∂γ ∂μ := by
      refine lintegral_congr fun ω ↦ (hgauss (Y ω)).symm.trans ?_
      exact lintegral_congr fun g ↦ by rw [mul_right_comm (Real.sqrt (2 * s)) (Y ω) g]
    _ = ∫⁻ g, ∫⁻ ω, ENNReal.ofReal (Real.exp ((Real.sqrt (2 * s) * g) * Y ω)) ∂μ ∂γ := by
      apply lintegral_lintegral_swap
      exact Measurable.aemeasurable (by unfold Function.uncurry; fun_prop)
    _ ≤ ∫⁻ g, ENNReal.ofReal (Real.exp ((s * (c : ℝ)) * g ^ 2)) ∂γ := by
      refine lintegral_mono fun g ↦ ?_
      rw [← ofReal_integral_eq_lintegral_ofReal
        (hsub.integrable_exp_mul (Real.sqrt (2 * s) * g))
        (ae_of_all _ fun _ ↦ Real.exp_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ Real.exp ((c : ℝ) * (Real.sqrt (2 * s) * g) ^ 2 / 2) := hsub.mgf_le _
        _ = _ := by rw [mul_pow, hsqrt]; congr 1; ring
    _ = _ := by
      have hg := integrable_exp_mul_sq_stdGaussian (t := s * (c : ℝ)) (by linarith)
      rw [← ofReal_integral_eq_lintegral_ofReal hg (ae_of_all _ fun _ ↦ Real.exp_nonneg _)]
      change ENNReal.ofReal (mgf (fun g : ℝ ↦ g ^ 2) γ (s * (c : ℝ))) = _
      rw [mgf_sq_stdGaussian, one_div, ← mul_assoc]
  have hnonneg : 0 ≤ᵐ[μ] (fun ω ↦ Real.exp (s * Y ω ^ 2)) :=
    ae_of_all _ fun _ ↦ Real.exp_nonneg _
  have hmeas : Measurable (fun ω ↦ Real.exp (s * Y ω ^ 2)) := by fun_prop
  have hint : Integrable (fun ω ↦ Real.exp (s * Y ω ^ 2)) μ :=
    ⟨hmeas.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hnonneg).2
      (hbound.trans_lt ENNReal.ofReal_lt_top)⟩
  have hEq : (fun ω ↦ Real.exp (s * X ω ^ 2)) =ᵐ[μ] (fun ω ↦ Real.exp (s * Y ω ^ 2)) :=
    hXY.mono fun _ h ↦ congrArg (fun x : ℝ ↦ Real.exp (s * x ^ 2)) h
  refine ⟨hint.congr hEq.symm, ?_⟩
  rw [integral_congr_ae hEq]
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnonneg] at hbound
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hbound

/-- **Sub-Gaussian empirical-mean deviation and its square exponential moment.** Let `μ` be a
probability measure, `m ≥ 1`, `D` a probability measure on a measurable space `A`, and
`S_1, …, S_m` independent random variables (`iIndepFun`) with values in `A`, each of law `D`
(`HasLaw`). Let `f` be a measurable function on `A` with values in `[0, 1]`, and
`Δ = E_D[f] - (f (S_1) + ⋯ + f (S_m)) / m`. Then `Δ` has a sub-Gaussian moment-generating function
with parameter `1 / (4 m)` (`HasSubgaussianMGF`), and `exp (2 (m - 1) Δ²)` is integrable with
expectation at most `√m`.

At `m = 1` the latter exponential is identically one. Hoeffding's lemma gives each centred summand
`f (S_i) / m`, which takes values in an interval of length `1 / m`, the parameter `1 / (4 m²)`;
independence adds the parameters, and `HasSubgaussianMGF.integral_exp_sq_le` with `s = 2 (m - 1)`
and `c = 1 / (4 m)` gives `1 / √(1 - (m - 1) / m) = √m`.

Sources: Wassily Hoeffding, *Probability Inequalities for Sums of Bounded Random Variables*,
Journal of the American Statistical Association 58(301) (1963), for Hoeffding's lemma;
S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From Theory to Algorithms*,
Cambridge University Press (2014), Lemma B.7 (p. 426), Hoeffding's lemma, and the proof of
Theorem 31.1 (pp. 416–417), which bounds the same exponential moment by `m`; `√m` is at most `m`,
and smaller for `m ≥ 2`. -/
theorem subgaussian_empirical_mean_deviation {A : Type*} [MeasurableSpace A]
    {D : Measure A} [IsProbabilityMeasure D] {m : ℕ} (hm : 0 < m)
    (S : Fin m → Ω → A) (hind : iIndepFun S μ) (hLaw : ∀ i, HasLaw (S i) D μ)
    {f : A → ℝ} (hf : Measurable f) (h01 : ∀ a, f a ∈ Set.Icc 0 1) :
    let Δ : Ω → ℝ := fun ω ↦ (∫ a, f a ∂D) - (∑ i, f (S i ω)) / (m : ℝ)
    HasSubgaussianMGF Δ (1 / (4 * (m : ℝ≥0))) μ ∧
      Integrable (fun ω ↦ Real.exp (2 * ((m : ℝ) - 1) * Δ ω ^ 2)) μ ∧
        (∫ ω, Real.exp (2 * ((m : ℝ) - 1) * Δ ω ^ 2) ∂μ) ≤ Real.sqrt (m : ℝ) := by
  intro Δ
  let a := ∫ x, f x ∂D
  let Y : Fin m → Ω → ℝ := fun i ω ↦ f (S i ω) - a
  have hindY : iIndepFun Y μ := hind.comp (fun _ x ↦ f x - a) (fun _ ↦ hf.sub_const a)
  have hsub (i : Fin m) : HasSubgaussianMGF (Y i) (1 / 4) μ := by
    have hmean : (∫ ω, f (S i ω) ∂μ) = a := (hLaw i).integral_comp hf.aestronglyMeasurable
    have key := hasSubgaussianMGF_of_mem_Icc
      (hf.comp_aemeasurable (hLaw i).aemeasurable) (ae_of_all μ fun ω ↦ h01 (S i ω))
    simpa [Y, hmean, show (2 : ℝ≥0) ^ 2 = 4 by norm_num] using key
  have hsum := HasSubgaussianMGF.sum_of_iIndepFun (s := Finset.univ) hindY (fun i _ ↦ hsub i)
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hmone : (1 : ℝ) ≤ m := by exact_mod_cast hm
  let invmSq : ℝ≥0 := ⟨(-(m : ℝ)⁻¹) ^ 2, sq_nonneg _⟩
  have hScale : invmSq * (∑ _i : Fin m, (1 / 4 : ℝ≥0)) = 1 / (4 * (m : ℝ≥0)) := by
    apply NNReal.coe_injective
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    change (-(m : ℝ)⁻¹) ^ 2 * ((m : ℝ) * (1 / 4)) = _
    field_simp [hmpos.ne']
  have hΔ : HasSubgaussianMGF Δ (1 / (4 * (m : ℝ≥0))) μ := by
    have hscaled := hsum.const_mul (-(m : ℝ)⁻¹)
    rw [hScale] at hscaled
    refine hscaled.congr (ae_of_all _ fun ω ↦ ?_)
    simp only [Y, Δ, a, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp [hmpos.ne']
    ring
  have hparam : 1 - 2 * (2 * ((m : ℝ) - 1)) * ((1 / (4 * (m : ℝ≥0)) : ℝ≥0) : ℝ) =
      1 / (m : ℝ) := by
    push_cast
    field_simp [hmpos.ne']
    ring
  have hlt : 2 * (2 * ((m : ℝ) - 1)) * ((1 / (4 * (m : ℝ≥0)) : ℝ≥0) : ℝ) < 1 := by
    have hp : 0 < (1 : ℝ) / m := one_div_pos.mpr hmpos
    linarith only [hparam, hp]
  obtain ⟨hint, hbound⟩ :=
    hΔ.integral_exp_sq_le (mul_nonneg (by norm_num) (sub_nonneg.mpr hmone)) hlt
  rw [hparam, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one, one_div_div,
    div_one] at hbound
  exact ⟨hΔ, hint, hbound⟩

end ProbabilityTheory
