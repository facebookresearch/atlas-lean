/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.RankinStripIntegral
public import MathlibExt.NumberTheory.ModularForms.CuspTiles
public import Mathlib.NumberTheory.ModularForms.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-!
# Integrals over the strip of the upper half-plane

The hyperbolic measure on the strip `0 ≤ re z < 1` of the upper half-plane is `dx dy / y²`
(`MetaMathlibExt.lintegral_strip_eq_iterated`, `MetaMathlibExt.integral_strip_eq_iterated`), and
for a cusp form `f` of weight `k ≥ 0` and `σ > 1` the integral of `|f|² y^{σ + k - 2}` over the
strip is finite (`MetaMathlibExt.lintegral_strip_norm_sq_ne_top`).
-/

@[expose] public section

open MeasureTheory Set Complex UpperHalfPlane
open scoped ENNReal

namespace MetaMathlibExt

-- The image of the strip `0 ≤ re z < 1` of the upper half-plane in `ℂ`, read in coordinates.
lemma equivRealProd_preimage_strip :
    Complex.measurableEquivRealProd ⁻¹' (Ico (0 : ℝ) 1 ×ˢ Ioi 0) =
      UpperHalfPlane.coe '' ModularGroup.strip := by
  ext w
  simp only [mem_preimage, Complex.measurableEquivRealProd, mem_prod, mem_Ico, mem_Ioi,
    mem_image, ModularGroup.strip, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨h0, h1⟩, him⟩
    exact ⟨⟨w, him⟩, ⟨h0, h1⟩, rfl⟩
  · rintro ⟨z, ⟨h0, h1⟩, rfl⟩
    exact ⟨⟨h0, h1⟩, z.im_pos⟩

-- The hyperbolic measure on the upper half-plane, restricted to `strip`, as `dx dy / y²` on
-- `[0, 1) × (0, ∞)`.
lemma lintegral_strip_eq_prod (H : ℂ → ℝ≥0∞) (hH : Measurable H) :
    ∫⁻ z in ModularGroup.strip, H z =
      ∫⁻ p in Ico (0 : ℝ) 1 ×ˢ Ioi 0,
        ENNReal.ofReal (p.2 ^ (-2 : ℝ)) * H (p.1 + p.2 * Complex.I) := by
  set ρ : ℂ → ℝ≥0∞ := fun w => ENNReal.ofReal (w.im ^ (-2 : ℝ)) with hρ
  have h1 : ∫⁻ z in ModularGroup.strip, H z =
      ∫⁻ z in ModularGroup.strip, ρ z * H z ∂(Measure.comap UpperHalfPlane.coe volume) := by
    rw [UpperHalfPlane.volume_def, setLIntegral_withDensity_eq_setLIntegral_mul _ _ _
      ModularGroup.measurableSet_strip]
    · refine setLIntegral_congr_fun ModularGroup.measurableSet_strip fun z _ => ?_
      simp only [Pi.mul_apply, hρ, coe_im]
      congr 1
      rw [Real.rpow_neg z.im_pos.le, Real.rpow_two, ← ENNReal.ofReal_coe_nnreal]
      congr 1
      simp [NNReal.coe_pow, one_div]
    · fun_prop
    · exact hH.comp measurable_coe
  set S := UpperHalfPlane.coe '' ModularGroup.strip with hS
  have hSm : MeasurableSet S :=
    measurableEmbedding_coe.measurableSet_image.2 ModularGroup.measurableSet_strip
  have h2 : ∫⁻ z in ModularGroup.strip, ρ z * H z ∂(Measure.comap UpperHalfPlane.coe volume) =
      ∫⁻ w in S, ρ w * H w := by
    rw [← measurableEmbedding_coe.lintegral_map (fun w => ρ w * H w),
      ← preimage_image_eq ModularGroup.strip UpperHalfPlane.coe_injective,
      ← measurableEmbedding_coe.restrict_map, measurableEmbedding_coe.map_comap,
      Measure.restrict_restrict hSm, inter_eq_left.2 (image_subset_range _ _)]
  rw [h1, h2, hS, ← equivRealProd_preimage_strip, ← Complex.volume_preserving_equiv_real_prod
    |>.setLIntegral_comp_preimage_emb Complex.measurableEquivRealProd.measurableEmbedding]
  refine setLIntegral_congr_fun ?_ fun w _ => ?_
  · exact Complex.measurableEquivRealProd.measurable (measurableSet_Ico.prod measurableSet_Ioi)
  · simp [hρ, Complex.measurableEquivRealProd, Complex.re_add_im]

-- An integral over the strip of the upper half-plane, with the hyperbolic measure, as an iterated
-- integral against `dx dy / y²`.
lemma lintegral_strip_eq_iterated (H : ℂ → ℝ≥0∞) (hH : Measurable H) :
    ∫⁻ z in ModularGroup.strip, H z =
      ∫⁻ y in Ioi (0 : ℝ), ∫⁻ x in Ioc (0 : ℝ) 1,
        ENNReal.ofReal (y ^ (-2 : ℝ)) * H (x + y * Complex.I) := by
  rw [lintegral_strip_eq_prod H hH, Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod_symm]
  · refine setLIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
    exact setLIntegral_congr Ico_ae_eq_Ioc
  · exact (((measurable_snd.pow_const _).ennreal_ofReal).mul
      (hH.comp (by fun_prop))).aemeasurable

-- The same for a complex-valued function whose norm has a finite integral over the strip.
lemma integral_strip_eq_iterated (F : ℂ → ℂ) (hF : Measurable F)
    (hfin : ∫⁻ z in ModularGroup.strip, ‖F z‖ₑ ≠ ⊤) :
    ∫ z in ModularGroup.strip, F z =
      ∫ y in Ioi (0 : ℝ), ∫ x in Ioc (0 : ℝ) 1, (y ^ (-2 : ℝ) : ℝ) • F (x + y * Complex.I) := by
  set G : ℝ × ℝ → ℂ := fun p => (p.2 ^ (-2 : ℝ) : ℝ) • F (p.1 + p.2 * Complex.I) with hG
  have hGm : Measurable G :=
    (measurable_snd.pow_const _).smul (hF.comp (by fun_prop))
  -- the integral as one over `[0, 1) × (0, ∞)`
  have h1 : ∫ z in ModularGroup.strip, F z = ∫ p in Ico (0 : ℝ) 1 ×ˢ Ioi 0, G p := by
    rw [UpperHalfPlane.volume_def, setIntegral_withDensity_eq_setIntegral_smul (by fun_prop) _
      ModularGroup.measurableSet_strip]
    set S := UpperHalfPlane.coe '' ModularGroup.strip with hS
    have hSm : MeasurableSet S :=
      measurableEmbedding_coe.measurableSet_image.2 ModularGroup.measurableSet_strip
    have hG' : ∀ z : ℍ, ((1 / NNReal.mk z.im z.im_pos.le) ^ 2 : NNReal) • F z =
        (fun w : ℂ => G (Complex.measurableEquivRealProd w)) (z : ℂ) := by
      intro z
      have he : Complex.measurableEquivRealProd (z : ℂ) = ((z : ℂ).re, (z : ℂ).im) := rfl
      have hz : (((z : ℂ).re : ℝ) : ℂ) + (((z : ℂ).im : ℝ) : ℂ) * Complex.I = (z : ℂ) :=
        Complex.re_add_im (z : ℂ)
      simp only [he, hG, hz]
      rw [NNReal.smul_def]
      congr 1
      have hpos : 0 < (z : ℂ).im := z.im_pos
      rw [Real.rpow_neg hpos.le, Real.rpow_two]
      simp [one_div]
    simp_rw [hG']
    rw [← measurableEmbedding_coe.integral_map (fun w : ℂ => G (Complex.measurableEquivRealProd w)),
      ← preimage_image_eq ModularGroup.strip UpperHalfPlane.coe_injective,
      ← measurableEmbedding_coe.restrict_map, measurableEmbedding_coe.map_comap,
      Measure.restrict_restrict hSm, inter_eq_left.2 (image_subset_range _ _),
      ← equivRealProd_preimage_strip]
    exact Complex.volume_preserving_equiv_real_prod.setIntegral_preimage_emb
      Complex.measurableEquivRealProd.measurableEmbedding G _
  -- integrability on the product
  have hint : Integrable G ((volume.restrict (Ico (0 : ℝ) 1)).prod (volume.restrict (Ioi 0))) := by
    refine ⟨hGm.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, Measure.prod_restrict, ← Measure.volume_eq_prod]
    have h := lintegral_strip_eq_prod (fun w => ‖F w‖ₑ) hF.eNorm
    have hc : ∀ p ∈ Ico (0 : ℝ) 1 ×ˢ Ioi 0, ‖G p‖ₑ =
        ENNReal.ofReal (p.2 ^ (-2 : ℝ)) * ‖F (p.1 + p.2 * Complex.I)‖ₑ := fun p hp => by
      rw [hG, eNorm_smul, Real.eNorm_eq_ofReal_abs,
        abs_of_nonneg (Real.rpow_nonneg (le_of_lt (mem_prod.1 hp).2) _)]
    rw [setLIntegral_congr_fun (measurableSet_Ico.prod measurableSet_Ioi) hc, ← h]
    exact hfin.lt_top
  rw [h1, Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm G hint]
  refine setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
  exact setIntegral_congr_set Ico_ae_eq_Ioc

-- A cusp form for an arithmetic group with `1` as a strict period is the `q`-series of its
-- `q`-expansion coefficients on the upper half-plane.
lemma eq_qSeries_qExpansion {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] {k : ℤ}
    {F : Type*} [FunLike F ℍ ℂ] [CuspFormClass F Γ k] (f : F) (hΓ : (1 : ℝ) ∈ Γ.strictPeriods)
    (z : ℍ) : f z = qSeries (fun n => (qExpansion 1 f).coeff n) (z : ℂ) := by
  rw [qSeries, (ModularForm.hasSum_qExpansion f one_pos hΓ z).tsum_eq.symm]
  refine tsum_congr fun n => ?_
  rw [Function.Periodic.qParam, ← Complex.exp_nat_mul]
  congr 2
  push_cast
  ring

-- The coefficients of a cusp form satisfy `∑ |a_n| e^{-2π n y} < ∞` for every `y > 0`.
lemma summable_norm_qExpansion_coeff_mul_exp {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]
    {k : ℤ} {F : Type*} [FunLike F ℍ ℂ] [CuspFormClass F Γ k] (f : F)
    (hΓ : (1 : ℝ) ∈ Γ.strictPeriods) {y : ℝ} (hy : 0 < y) :
    Summable fun n : ℕ => ‖(qExpansion 1 f).coeff n‖ * Real.exp (-(2 * Real.pi * n * y)) := by
  set z : ℍ := ⟨(y / 2 : ℝ) * Complex.I, by simp; linarith⟩ with hz
  have hsum := (ModularForm.hasSum_qExpansion f one_pos hΓ z).summable
  have h0 := hsum.tendsto_atTop_zero
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      ‖(qExpansion 1 f).coeff n • Function.Periodic.qParam 1 (z : ℂ) ^ n‖ ≤ 1 :=
    (h0.norm.eventually (ge_mem_nhds (by norm_num : ‖(0 : ℂ)‖ < 1)))
  have hq : ‖Function.Periodic.qParam 1 (z : ℂ)‖ = Real.exp (-(Real.pi * y)) := by
    rw [Function.Periodic.qParam, Complex.norm_exp]
    congr 1
    simp [hz]
    ring
  refine Summable.of_norm_bounded_eventually (g := fun n : ℕ => Real.exp (-(Real.pi * y)) ^ n)
    (summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.2 (by nlinarith [Real.pi_pos]))) ?_
  refine (Nat.cofinite_eq_atTop ▸ hev).mono fun n hn => ?_
  rw [norm_smul, norm_pow, hq] at hn
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hexp : Real.exp (-(2 * Real.pi * n * y)) =
      Real.exp (-(Real.pi * y)) ^ n * Real.exp (-(Real.pi * y)) ^ n := by
    rw [← mul_pow, ← Real.exp_add, ← Real.exp_nat_mul]
    congr 1
    ring
  rw [hexp, ← mul_assoc]
  exact mul_le_of_le_one_left (by positivity) hn

/-- **Finiteness of Rankin's strip integrals for cusp forms.** Let `f` be a cusp form of weight
`k ≥ 0` for an arithmetic subgroup `Γ` of `GL(2, ℝ)` with `1 ∈ Γ.strictPeriods`, with
`q`-expansion coefficients `a_n = (qExpansion 1 f).coeff n`, so that `f = qSeries a` on the upper
half-plane (`eq_qSeries_qExpansion`). Then for every real `σ > 1`
$$\int_0^\infty \int_0^1 |f(x + iy)|^2\, y^{\sigma + k - 2}\, dx\, dy < \infty.$$
These are the integrals whose finiteness Rankin's integral over the strip
(`rankin_integral_strip`) takes as hypotheses.

`y^k |f|²` is bounded on the upper half-plane (`CuspFormClass.petersson_bounded_left`), which
bounds the integrand by `C y^{σ - 2}` for `y` bounded, and `f = O(e^{-2π y})` as `y → ∞`
(`CuspFormClass.exp_decay_atImInfty`), which bounds it by `c² y^{σ + k - 2} e^{-4π y}` for `y`
large.

Source: the bounds and this proof are worked out here. Rankin's identity in A. P. Ogg, *On a
convolution of L-series*, Invent. Math. 7 (1969), 297–312, §2, p. 302 (cited, not read), contains
the convergence of these integrals for `Re s > 1`. -/
lemma lintegral_strip_norm_sq_ne_top {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] {k : ℤ}
    {F : Type*} [FunLike F ℍ ℂ] [CuspFormClass F Γ k] (f : F) (hΓ : (1 : ℝ) ∈ Γ.strictPeriods)
    (hk : 0 ≤ k) {σ : ℝ} (hσ : 1 < σ) :
    ∫⁻ y in Ioi (0 : ℝ), ∫⁻ x in Ioc (0 : ℝ) 1,
      ENNReal.ofReal (‖qSeries (fun n => (qExpansion 1 f).coeff n) (x + y * Complex.I)‖ ^ 2 *
        y ^ (σ + k - 2)) ≠ ⊤ := by
  set a := fun n => (qExpansion 1 f).coeff n with ha
  obtain ⟨C, hC⟩ := CuspFormClass.petersson_bounded_left k Γ f f
  have hP : ∀ τ : ℍ, ‖f τ‖ ^ 2 * τ.im ^ k ≤ C := fun τ => by
    have h := hC τ
    rw [UpperHalfPlane.petersson, norm_mul, norm_mul, Complex.norm_conj, norm_zpow,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos τ.im_pos] at h
    nlinarith [h]
  obtain ⟨c, hc, hw⟩ := (CuspFormClass.exp_decay_atImInfty f one_pos hΓ).exists_pos
  obtain ⟨A, hA⟩ := (UpperHalfPlane.atImInfty_mem _).1 hw.bound
  set A' := max A 1 with hA'
  have hA'pos : 0 < A' := lt_of_lt_of_le one_pos (le_max_right _ _)
  set g : ℝ → ℝ := fun y => (if y ≤ A' then C * y ^ (σ - 2) else 0) +
    c ^ 2 * (y ^ (σ + k - 2) * Real.exp (-(4 * Real.pi) * y)) with hg
  have hb : ∀ x y : ℝ, 0 < y →
      ‖qSeries a (x + y * Complex.I)‖ ^ 2 * y ^ (σ + k - 2) ≤ g y := by
    intro x y hy
    set τ : ℍ := ⟨x + y * Complex.I, by simpa using hy⟩ with hτ
    have hτim : τ.im = y := by simp [hτ, UpperHalfPlane.im]
    have hq : qSeries a (x + y * Complex.I) = f τ := (eq_qSeries_qExpansion f hΓ τ).symm
    rw [hq]
    have hsplit : y ^ (σ + k - 2) = y ^ k * y ^ (σ - 2) := by
      rw [← Real.rpow_intCast, ← Real.rpow_add hy]; ring_nf
    have h2 : 0 ≤ c ^ 2 * (y ^ (σ + k - 2) * Real.exp (-(4 * Real.pi) * y)) := by positivity
    by_cases hyA : y ≤ A'
    · rw [hg]
      simp only [hyA, ite_true]
      have := hP τ
      rw [hτim] at this
      calc ‖f τ‖ ^ 2 * y ^ (σ + k - 2) = (‖f τ‖ ^ 2 * y ^ k) * y ^ (σ - 2) := by
            rw [hsplit]; ring
        _ ≤ C * y ^ (σ - 2) := mul_le_mul_of_nonneg_right this (Real.rpow_nonneg hy.le _)
        _ ≤ _ := le_add_of_nonneg_right h2
    · rw [hg]
      simp only [hyA, ite_false, zero_add]
      push Not at hyA
      have hτA : A ≤ τ.im := by rw [hτim]; exact (le_max_left _ _).trans hyA.le
      have hd := hA τ hτA
      simp only [mem_ofPred_eq, Real.norm_eq_abs, Real.abs_exp, div_one, hτim] at hd
      have hf0 : 0 ≤ ‖f τ‖ := norm_nonneg _
      have hsq : ‖f τ‖ ^ 2 ≤ c ^ 2 * Real.exp (-(4 * Real.pi) * y) := by
        have : Real.exp (-(4 * Real.pi) * y) = Real.exp (-2 * Real.pi * y) ^ 2 := by
          rw [← Real.exp_nat_mul]; ring_nf
        rw [this, ← mul_pow]
        exact pow_le_pow_left₀ hf0 hd 2
      have hy2 : 0 ≤ y ^ (σ + k - 2) := Real.rpow_nonneg hy.le _
      nlinarith
  -- integrability of the bound
  have hint1 : IntegrableOn (fun y : ℝ => if y ≤ A' then C * y ^ (σ - 2) else 0) (Ioi 0) := by
    have hI : IntegrableOn (fun y : ℝ => C * y ^ (σ - 2)) (Ioc 0 A') :=
      (((intervalIntegral.integrableOn_Ioo_rpow_iff hA'pos).2 (by linarith)).congr_set_ae
        Ioo_ae_eq_Ioc.symm).const_mul C
    have he : (fun y : ℝ => if y ≤ A' then C * y ^ (σ - 2) else 0) =
        (Iic A').indicator (fun y => C * y ^ (σ - 2)) := by
      funext y; simp [Set.indicator, Set.mem_Iic]
    rw [he, IntegrableOn, integrable_indicator_iff measurableSet_Iic, IntegrableOn,
      Measure.restrict_restrict measurableSet_Iic, Set.Iic_inter_Ioi]
    exact hI
  have hint2 : IntegrableOn (fun y : ℝ => c ^ 2 * (y ^ (σ + k - 2) *
      Real.exp (-(4 * Real.pi) * y))) (Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := σ + k - 2)
      (b := 4 * Real.pi) (by have : (0 : ℝ) ≤ k := by exact_mod_cast hk
                             linarith) one_pos (by positivity)
    refine (h.congr_fun (fun y hy => ?_) measurableSet_Ioi).const_mul _
    simp [Real.rpow_one, neg_mul]
  have hfin := (hint1.add hint2).setLIntegral_lt_top
  refine ne_top_of_le_ne_top hfin.ne (setLIntegral_mono' measurableSet_Ioi fun y hy => ?_)
  calc ∫⁻ x in Ioc (0 : ℝ) 1, ENNReal.ofReal (‖qSeries a (x + y * Complex.I)‖ ^ 2 *
        y ^ (σ + k - 2))
      ≤ ∫⁻ x in Ioc (0 : ℝ) 1, ENNReal.ofReal (g y) :=
        setLIntegral_mono' measurableSet_Ioc fun x _ => ENNReal.ofReal_le_ofReal (hb x y hy)
    _ = ENNReal.ofReal (g y) := by simp [Real.volume_Ioc]
    _ = _ := rfl

end MetaMathlibExt
