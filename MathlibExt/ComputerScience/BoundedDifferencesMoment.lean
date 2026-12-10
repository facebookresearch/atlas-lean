/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Probability.Moments.SubGaussian
import MathlibExt.Probability.Concentration.McDiarmidPi

/-!
# Moment form of the bounded differences inequality

Let `μ i` be the laws of independent random variables in a common measurable space, and let
`f` be measurable. If changing one coordinate changes `f` by at most `β ≥ 0`, then for every
real `p ≥ 2`, the centered Lᵖ norm under the product law is at most `2 * √(n * p) * β`.

## Main results

* `ProbabilityTheory.eLpNorm_sub_integral_le_of_bounded_differences`: the centered `eLpNorm`
  bound stated above; the extended-valued norm bound also asserts finiteness.

## Proof outline

McDiarmid's inequality (`ProbabilityTheory.hasSubgaussianMGF_sub_integral_of_bounded_differences`)
makes `f - E[f]` sub-Gaussian with variance proxy `n * β ^ 2 / 4`. The proof bounds the `p`-th
moment through the moment-generating function: pointwise, `|x| ^ p` is at most a constant times
`exp (t * x) + exp ((-t) * x)`, by the scalar estimate `v ^ p ≤ exp (p * (v - 1))` (from
`log v ≤ v - 1`), and integrating gives `∫ ‖X‖ ^ p ≤ K * 2 * exp (p / 2)` at the tuned scale
`t = √p / σ`. Rearranging yields the claimed bound. If the proxy is `0`, `f - E[f]` vanishes
almost surely and the bound is trivial.

## References

* O. Bousquet, Y. Klochkov and N. Zhivotovskiy, *Sharper Bounds for Uniformly Stable
  Algorithms*, COLT 2020, arXiv:1910.07833, Lemma 2.
-/

public section

open MeasureTheory

namespace ProbabilityTheory

/-- Scalar estimate behind the moment bound: for `v ≥ 0` and `p > 0`,
`v ^ p ≤ exp (p * (v - 1))`, since `log v ≤ v - 1`. -/
private theorem rpow_le_exp_mul_sub_one {v p : ℝ} (hv : 0 ≤ v) (hp : 0 < p) :
    v ^ p ≤ Real.exp (p * (v - 1)) := by
  rcases eq_or_lt_of_le hv with rfl | hvpos
  · rw [Real.zero_rpow (ne_of_gt hp)]
    exact (Real.exp_pos _).le
  · rw [Real.rpow_def_of_pos hvpos]
    apply Real.exp_le_exp.mpr
    calc Real.log v * p ≤ (v - 1) * p :=
            mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos hvpos) hp.le
      _ = p * (v - 1) := by ring

/-- Pointwise moment-versus-MGF bound: for `t > 0` and `p > 0`, `|x| ^ p` is at most
`(p / t) ^ p * exp (-p)` times `exp (t * x) + exp ((-t) * x)`. -/
private theorem abs_rpow_le_mul_add_exp {x t p : ℝ} (ht : 0 < t) (hp : 0 < p) :
    |x| ^ p ≤ (p / t) ^ p * Real.exp (-p) *
      (Real.exp (t * x) + Real.exp ((-t) * x)) := by
  have hS : Real.exp (t * |x|) ≤ Real.exp (t * x) + Real.exp ((-t) * x) := by
    rcases le_total (0 : ℝ) x with hx | hx
    · rw [abs_of_nonneg hx]
      exact le_add_of_nonneg_right (Real.exp_nonneg _)
    · rw [abs_of_nonpos hx]
      have htx : t * (-x) = (-t) * x := by ring
      rw [htx]
      exact le_add_of_nonneg_left (Real.exp_nonneg _)
  set v : ℝ := t * |x| / p with hv_def
  have hp_ne : p ≠ 0 := ne_of_gt hp
  have ht_ne : t ≠ 0 := ne_of_gt ht
  have hv_nonneg : 0 ≤ v := by
    rw [hv_def]
    positivity
  have hpv : p * v = t * |x| := by
    rw [hv_def]
    field_simp
  have hpt_nonneg : 0 ≤ p / t := div_nonneg hp.le ht.le
  have huv : |x| = (p / t) * v := by
    rw [hv_def]
    field_simp
  have hexp : Real.exp (p * (v - 1)) = Real.exp (-p) * Real.exp (t * |x|) := by
    have hex : p * (v - 1) = (-p) + t * |x| := by linear_combination hpv
    rw [hex, Real.exp_add]
  have hkey : v ^ p ≤ Real.exp (-p) * Real.exp (t * |x|) :=
    (rpow_le_exp_mul_sub_one hv_nonneg hp).trans_eq hexp
  have hstep : |x| ^ p ≤ (p / t) ^ p * Real.exp (-p) * Real.exp (t * |x|) := by
    calc |x| ^ p = (p / t) ^ p * v ^ p := by
            rw [huv, Real.mul_rpow hpt_nonneg hv_nonneg]
      _ ≤ (p / t) ^ p * (Real.exp (-p) * Real.exp (t * |x|)) :=
            mul_le_mul_of_nonneg_left hkey (Real.rpow_nonneg hpt_nonneg p)
      _ = (p / t) ^ p * Real.exp (-p) * Real.exp (t * |x|) := by ring
  have hK_nonneg : 0 ≤ (p / t) ^ p * Real.exp (-p) :=
    mul_nonneg (Real.rpow_nonneg hpt_nonneg p) (Real.exp_nonneg _)
  calc |x| ^ p ≤ (p / t) ^ p * Real.exp (-p) * Real.exp (t * |x|) := hstep
    _ ≤ (p / t) ^ p * Real.exp (-p) * (Real.exp (t * x) + Real.exp ((-t) * x)) :=
          mul_le_mul_of_nonneg_left hS hK_nonneg

/-- **Moment form of the bounded differences inequality.** Let `μ i` be the laws of
independent random variables in a common measurable space, and let `f` be measurable.
If changing one coordinate changes `f` by at most `β ≥ 0`, then for every real `p ≥ 2`,
the centered Lᵖ norm is at most `2 * Real.sqrt (n * p) * β`.

Independence is represented by the product law `Measure.pi μ`; the marginals may differ.
The extended-valued norm bound also asserts finiteness.

Source: O. Bousquet, Y. Klochkov and N. Zhivotovskiy, *Sharper Bounds for Uniformly Stable
Algorithms*, COLT 2020, arXiv:1910.07833, Lemma 2. -/
public theorem eLpNorm_sub_integral_le_of_bounded_differences
    {n : ℕ} {𝓧 : Type*} [MeasurableSpace 𝓧] (μ : Fin n → Measure 𝓧)
    [∀ i, IsProbabilityMeasure (μ i)] (f : (Fin n → 𝓧) → ℝ) (hf : Measurable f)
    (β : ℝ) (hβ : 0 ≤ β)
    (hfc : ∀ x i y, |f (Function.update x i y) - f x| ≤ β) (p : ℝ) (hp : 2 ≤ p) :
    eLpNorm (fun x => f x - ∫ y, f y ∂Measure.pi μ) (ENNReal.ofReal p) (Measure.pi μ) ≤
      ENNReal.ofReal (2 * Real.sqrt ((n : ℝ) * p) * β)
    := by
  have hp_pos : 0 < p := by linarith
  have hp_nonneg : 0 ≤ p := hp_pos.le
  set C : NNReal := ∑ _ : Fin n, (β.toNNReal ^ 2 / 4) with hC_def
  have hfc' : ∀ x i y, |f (Function.update x i y) - f x| ≤ ((β.toNNReal : NNReal) : ℝ) :=
    fun x i y => by rw [Real.coe_toNNReal _ hβ]; exact hfc x i y
  have hsub : HasSubgaussianMGF (fun x => f x - ∫ y, f y ∂Measure.pi μ) C (Measure.pi μ) :=
    hasSubgaussianMGF_sub_integral_of_bounded_differences hf hfc'
  set X : (Fin n → 𝓧) → ℝ := fun x => f x - ∫ y, f y ∂Measure.pi μ with hX_def
  by_cases hC0 : C = 0
  · rw [hC0] at hsub
    have hX0 : X =ᵐ[Measure.pi μ] 0 := hsub.ae_eq_zero_of_hasSubgaussianMGF_zero
    rw [eLpNorm_eq_zero_of_ae_zero hX0]
    exact bot_le
  · have hClt : 0 < C := by
      rcases lt_or_eq_of_le (show (0 : NNReal) ≤ C from zero_le) with h | h
      · exact h
      · exact absurd h.symm hC0
    have hCpos : 0 < (C : ℝ) := NNReal.coe_pos.mpr hClt
    have hCne : (C : ℝ) ≠ 0 := ne_of_gt hCpos
    have hC : ((C : NNReal) : ℝ) = (n : ℝ) * β ^ 2 / 4 := by
      rw [hC_def, NNReal.coe_sum]
      simp only [NNReal.coe_div, NNReal.coe_pow, Real.coe_toNNReal β hβ, NNReal.coe_ofNat]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      simp only [nsmul_eq_mul]
      ring
    set σ : ℝ := Real.sqrt (C : ℝ) with hσ_def
    have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hCpos
    have hσ_sq : σ ^ 2 = (C : ℝ) := Real.sq_sqrt hCpos.le
    set t : ℝ := Real.sqrt p / σ with ht_def
    have ht_pos : 0 < t := div_pos (Real.sqrt_pos.mpr hp_pos) hσ_pos
    have hσ_ne : σ ≠ 0 := ne_of_gt hσ_pos
    have hsqrtp_ne : Real.sqrt p ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp_pos)
    have hpt : p / t = σ * Real.sqrt p := by
      rw [ht_def]
      field_simp
      rw [Real.sq_sqrt hp_nonneg]
    have ht_sq : t ^ 2 = p / (C : ℝ) := by
      rw [ht_def, div_pow, Real.sq_sqrt hp_nonneg, hσ_sq]
    have hct : (C : ℝ) * t ^ 2 / 2 = p / 2 := by
      rw [ht_sq]
      field_simp
    have hXmeas : Measurable X := by
      rw [hX_def]
      exact hf.sub_const _
    have hmgf1 : ∫ x, Real.exp (t * X x) ∂Measure.pi μ ≤ Real.exp ((C : ℝ) * t ^ 2 / 2) :=
      hsub.mgf_le t
    have hmgf2 : ∫ x, Real.exp ((-t) * X x) ∂Measure.pi μ ≤ Real.exp ((C : ℝ) * t ^ 2 / 2) := by
      have h := hsub.mgf_le (-t)
      rw [show ((-t : ℝ)) ^ 2 = t ^ 2 from by ring] at h
      exact h
    have h1int : Integrable (fun x => Real.exp (t * X x)) (Measure.pi μ) :=
      hsub.integrable_exp_mul t
    have h2int : Integrable (fun x => Real.exp ((-t) * X x)) (Measure.pi μ) :=
      hsub.integrable_exp_mul (-t)
    set K : ℝ := (p / t) ^ p * Real.exp (-p) with hK_def
    have hK_nonneg : 0 ≤ K := by
      rw [hK_def]
      exact mul_nonneg (Real.rpow_nonneg (div_nonneg hp_nonneg ht_pos.le) p)
        (Real.exp_nonneg _)
    have hbound : Integrable
        (fun x => K * (Real.exp (t * X x) + Real.exp ((-t) * X x))) (Measure.pi μ) :=
      (h1int.add h2int).const_mul K
    have hpoint : ∀ x, ‖X x‖ ^ p ≤ K * (Real.exp (t * X x) + Real.exp ((-t) * X x)) := by
      intro x
      rw [Real.norm_eq_abs, hK_def]
      exact abs_rpow_le_mul_add_exp ht_pos hp_pos
    have hf0meas : AEStronglyMeasurable (fun x => ‖X x‖ ^ p) (Measure.pi μ) :=
      ((Real.continuous_rpow_const hp_nonneg).measurable.comp hXmeas.norm).aestronglyMeasurable
    have hf0int : Integrable (fun x => ‖X x‖ ^ p) (Measure.pi μ) :=
      Integrable.mono' hbound hf0meas (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
        exact hpoint x)
    have hg_eq : (∫ x, K * (Real.exp (t * X x) + Real.exp ((-t) * X x)) ∂Measure.pi μ)
        = K * ((∫ x, Real.exp (t * X x) ∂Measure.pi μ) +
          (∫ x, Real.exp ((-t) * X x) ∂Measure.pi μ)) := by
      rw [integral_const_mul, integral_add h1int h2int]
    have hmono : (∫ x, ‖X x‖ ^ p ∂Measure.pi μ)
        ≤ (∫ x, K * (Real.exp (t * X x) + Real.exp ((-t) * X x)) ∂Measure.pi μ) :=
      integral_mono hf0int hbound hpoint
    have hS1 : (∫ x, ‖X x‖ ^ p ∂Measure.pi μ) ≤ K * (2 * Real.exp (p / 2)) := by
      refine hmono.trans ?_
      rw [hg_eq]
      have hEE : (∫ x, Real.exp (t * X x) ∂Measure.pi μ) +
          (∫ x, Real.exp ((-t) * X x) ∂Measure.pi μ) ≤ 2 * Real.exp (p / 2) := by
        have e1 := hmgf1
        have e2 := hmgf2
        rw [hct] at e1 e2
        linarith [e1, e2]
      exact mul_le_mul_of_nonneg_left hEE hK_nonneg
    have hS_nonneg : 0 ≤ ∫ x, ‖X x‖ ^ p ∂Measure.pi μ :=
      integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) p
    have hM : 2 * Real.sqrt ((n : ℝ) * p) * β = 4 * (σ * Real.sqrt p) := by
      have ha2 : (2 * Real.sqrt ((n : ℝ) * p) * β) ^ 2 = 4 * ((n : ℝ) * p) * β ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (n : ℝ) * p)]
        ring
      have hb2 : (4 * (σ * Real.sqrt p)) ^ 2 = 4 * ((n : ℝ) * p) * β ^ 2 := by
        rw [mul_pow, mul_pow, hσ_sq, Real.sq_sqrt hp_nonneg, hC]
        ring
      have h := sq_eq_sq_iff_eq_or_eq_neg.mp (ha2.trans hb2.symm)
      rcases h with h | h
      · exact h
      · have ha0 : 0 ≤ 2 * Real.sqrt ((n : ℝ) * p) * β :=
          mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hβ
        have hb0 : 0 ≤ 4 * (σ * Real.sqrt p) :=
          mul_nonneg (by norm_num) (mul_nonneg hσ_pos.le (Real.sqrt_nonneg _))
        linarith
    have hM_nonneg : 0 ≤ 2 * Real.sqrt ((n : ℝ) * p) * β :=
      mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hβ
    have hE : Real.exp (-p) * (2 * Real.exp (p / 2)) ≤ (4 : ℝ) ^ p := by
      have hexp1 : Real.exp (-p) * Real.exp (p / 2) = Real.exp (-p / 2) := by
        rw [← Real.exp_add]
        congr 1
        ring
      have h2E : Real.exp (-p) * (2 * Real.exp (p / 2)) = 2 * Real.exp (-p / 2) := by
        calc Real.exp (-p) * (2 * Real.exp (p / 2))
            = 2 * (Real.exp (-p) * Real.exp (p / 2)) := by ring
          _ = 2 * Real.exp (-p / 2) := by rw [hexp1]
      have h4p : (2 : ℝ) ≤ (4 : ℝ) ^ p := by
        calc (2 : ℝ) ≤ (4 : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]; norm_num
          _ ≤ (4 : ℝ) ^ p := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      calc Real.exp (-p) * (2 * Real.exp (p / 2)) = 2 * Real.exp (-p / 2) := h2E
        _ ≤ 2 * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          rw [Real.exp_le_one_iff]
          linarith
        _ = 2 := by ring
        _ ≤ (4 : ℝ) ^ p := h4p
    have hSM : (∫ x, ‖X x‖ ^ p ∂Measure.pi μ) ≤ (2 * Real.sqrt ((n : ℝ) * p) * β) ^ p := by
      refine hS1.trans ?_
      rw [hM, Real.mul_rpow (by norm_num) (mul_nonneg hσ_pos.le (Real.sqrt_nonneg _))]
      rw [hK_def, hpt]
      calc (σ * Real.sqrt p) ^ p * Real.exp (-p) * (2 * Real.exp (p / 2))
          = (σ * Real.sqrt p) ^ p * (Real.exp (-p) * (2 * Real.exp (p / 2))) := by ring
        _ ≤ (σ * Real.sqrt p) ^ p * (4 : ℝ) ^ p :=
            mul_le_mul_of_nonneg_left hE
              (Real.rpow_nonneg (mul_nonneg hσ_pos.le (Real.sqrt_nonneg _)) p)
        _ = (4 : ℝ) ^ p * (σ * Real.sqrt p) ^ p := by ring
    have hXaes : AEStronglyMeasurable X (Measure.pi μ) := hXmeas.aestronglyMeasurable
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal
      (ne_of_gt (ENNReal.ofReal_pos.mpr hp_pos)) ENNReal.ofReal_ne_top hXaes]
    rw [ENNReal.toReal_ofReal hp_nonneg]
    have hinner : (∫⁻ x, ‖X x‖ₑ ^ p ∂Measure.pi μ)
        = ENNReal.ofReal (∫ x, ‖X x‖ ^ p ∂Measure.pi μ) := by
      have hcongr : (∫⁻ x, ‖X x‖ₑ ^ p ∂Measure.pi μ)
          = ∫⁻ x, ENNReal.ofReal (‖X x‖ ^ p) ∂Measure.pi μ := by
        apply lintegral_congr
        intro x
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_nonneg]
      rw [hcongr,
        ofReal_integral_eq_lintegral_ofReal hf0int
          (Filter.Eventually.of_forall fun x => Real.rpow_nonneg (norm_nonneg _) p)]
    rw [hinner, ENNReal.ofReal_rpow_of_nonneg hS_nonneg (div_nonneg zero_le_one hp_pos.le)]
    apply ENNReal.ofReal_le_ofReal
    have hpp : p * (1 / p) = 1 := by
      rw [mul_one_div, div_self (ne_of_gt hp_pos)]
    calc (∫ x, ‖X x‖ ^ p ∂Measure.pi μ) ^ (1 / p)
        ≤ ((2 * Real.sqrt ((n : ℝ) * p) * β) ^ p) ^ (1 / p) :=
          Real.rpow_le_rpow hS_nonneg hSM (div_nonneg zero_le_one hp_pos.le)
      _ = 2 * Real.sqrt ((n : ℝ) * p) * β := by
          rw [← Real.rpow_mul hM_nonneg, hpp, Real.rpow_one]

end ProbabilityTheory
