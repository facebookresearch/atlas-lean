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

* ATLAS, *Exponential moment of the square of a sub-Gaussian variable and of an empirical-mean
  deviation*, Proof sketch (Gaussian averaging and specialization to the empirical mean).
* Wassily Hoeffding, *Probability Inequalities for Sums of Bounded Random Variables*,
  Journal of the American Statistical Association 58(301) (1963), 13–30, Lemma 1.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Exponential moment of a sub-Gaussian square.** On a probability space, if `X` has a
sub-Gaussian MGF with nonnegative variance proxy `c`, then for `s ≥ 0` with `2 * s * c < 1`,
`ω ↦ exp (s * X ω ^ 2)` is integrable and its expectation is at most `1 / √(1 - 2 * s * c)`.
The range includes `s = 0` and `c = 0`.

Source: ATLAS, *Exponential moment of the square of a sub-Gaussian variable and of an
empirical-mean deviation*, Proof sketch (Gaussian averaging). -/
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

/-- **Sub-Gaussian empirical-mean deviation and its square exponential moment.** Let `m > 0`
and let the independent samples `S i`, indexed by `Fin m` on a probability space with measure
`μ`, each have probability law `D`. For a measurable score `f` taking values in `[0, 1]`, put
`Δ = E_D[f] - (∑ i, f (S i)) / m`. Then `Δ` has a sub-Gaussian MGF with proxy `1 / (4 * m)`,
and `exp (2 * (m - 1) * Δ ^ 2)` is integrable with expectation at most `√m`. At `m = 1`
the latter exponential is identically one.

Source: ATLAS, *Exponential moment of the square of a sub-Gaussian variable and of an
empirical-mean deviation*, Proof sketch (empirical mean); Wassily Hoeffding,
*Probability Inequalities for Sums of Bounded Random Variables*, Lemma 1 (bounded summands). -/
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
