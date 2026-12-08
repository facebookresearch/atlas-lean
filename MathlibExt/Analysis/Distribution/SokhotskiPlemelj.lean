/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Distribution.CauchyKernelFourier
import Mathlib.Analysis.Calculus.DSlope
public import MathlibExt.Analysis.Distribution.CauchyPrincipalValue
public import MathlibExt.Analysis.Distribution.PlemeljLimitTemperedDistribution
public import Mathlib.Analysis.Distribution.Support
public import Mathlib.Basic.Real.Sign

open Filter MeasureTheory Set
open scoped FourierTransform Real Topology

namespace MathlibExt.Analysis.Distribution.SokhotskiPlemeljWanted

open CauchyPrincipalValueWanted PlemeljLimitTemperedDistributionWanted

noncomputable section

/-- Complexification of the symmetric principal-value limit, using the proved real-valued
principal-value theorem on the real and imaginary parts of a Schwartz function. -/
@[expose] public def principalValuePairing (φ : SchwartzMap ℝ ℂ) : ℂ :=
  Complex.ofReal (Classical.choose (cauchyPrincipalValue_exists (φ.postcompCLM Complex.reCLM))) +
    Complex.I *
      Complex.ofReal (Classical.choose (cauchyPrincipalValue_exists (φ.postcompCLM Complex.imCLM)))

/-- For every complex-valued Schwartz function $\varphi$ on $\mathbb R$, the tempered distribution
$u_+$ is defined by $\langle u_+,\varphi\rangle=\lim_{\varepsilon\downarrow0}
\int_{\mathbb R}\varphi(x)/(x+i\varepsilon)\,dx$. -/
@[expose] public def uPlus : TemperedDistribution ℝ ℂ :=
  Classical.choose exists_temperedDistribution_tendsto_inv_add_mul_I.2

/-- For every complex-valued Schwartz function $\varphi$ on $\mathbb R$, the tempered distribution
$u_-$ is defined by $\langle u_-,\varphi\rangle=\lim_{\varepsilon\downarrow0}
\int_{\mathbb R}\varphi(x)/(x-i\varepsilon)\,dx$. -/
@[expose] public def uMinus : TemperedDistribution ℝ ℂ :=
  Classical.choose
    (Classical.choose_spec exists_temperedDistribution_tendsto_inv_add_mul_I.2)


private theorem integrableOn_div_real {f : ℝ → ℂ} (hf : Integrable f)
    {s : Set ℝ} (hs : MeasurableSet s) {a : ℝ} (ha : 0 < a)
    (hbound : ∀ x ∈ s, a ≤ |x|) :
    IntegrableOn (fun x => f x / (x : ℂ)) s := by
  have hm : AEMeasurable (fun x => f x / (x : ℂ)) volume :=
    hf.aestronglyMeasurable.aemeasurable.div Complex.continuous_ofReal.measurable.aemeasurable
  refine (hf.norm.const_mul a⁻¹).integrableOn.mono'
    (hm.aestronglyMeasurable.mono_measure Measure.restrict_le_self) ?_
  filter_upwards [ae_restrict_mem hs] with x hx
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, mul_comm, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (norm_nonneg _) ha (hbound x hx)

private theorem integrable_reg (φ : SchwartzMap ℝ ℂ) (ε : ℝ) (hε : 0 < ε) :
    Integrable (fun x : ℝ => ((x : ℂ) + ε * Complex.I)⁻¹ * φ x) ∧
    Integrable (fun x : ℝ => ((x : ℂ) - ε * Complex.I)⁻¹ * φ x) := by
  have h (s : ℝ) (hs : |s| = ε) :
      Integrable (fun x : ℝ => ((x : ℂ) + s * Complex.I)⁻¹ * φ x) := by
    refine (φ.integrable.norm.const_mul ε⁻¹).mono' (by fun_prop) ?_
    apply ae_of_all
    intro x
    have hnorm : ε ≤ ‖(x : ℂ) + s * Complex.I‖ := by
      simpa [Complex.add_im, Complex.mul_im, hs] using
        (Complex.abs_im_le_norm ((x : ℂ) + s * Complex.I))
    rw [norm_mul, norm_inv]
    exact mul_le_mul_of_nonneg_right
      ((inv_le_inv₀ (hε.trans_le hnorm) hε).2 hnorm) (norm_nonneg _)
  exact ⟨h ε (abs_of_pos hε), by simpa [neg_mul, sub_eq_add_neg] using h (-ε) (by simp [hε.le])⟩

private theorem average_reciprocals (x ε : ℝ) (hε : 0 < ε) :
    (((x : ℂ) + ε * Complex.I)⁻¹ + ((x : ℂ) - ε * Complex.I)⁻¹) =
      2 * (x : ℂ) / ((x : ℂ)^2 + (ε : ℂ)^2) := by
  have hp : ((x : ℂ) + ε * Complex.I) ≠ 0 := by
    intro h
    have hi := congrArg Complex.im h
    simp [Complex.add_im, Complex.mul_im, hε.ne'] at hi
  have hm : ((x : ℂ) - ε * Complex.I) ≠ 0 := by
    intro h
    have hi := congrArg Complex.im h
    simp [Complex.sub_im, Complex.mul_im, hε.ne'] at hi
  have hd : ((x : ℂ) + ε * Complex.I) * ((x : ℂ) - ε * Complex.I) =
      (x : ℂ)^2 + (ε : ℂ)^2 := by
    linear_combination -(ε : ℂ)^2 * Complex.I_sq
  rw [← hd]
  field_simp
  ring

private theorem regularized_pair_eq (φ : SchwartzMap ℝ ℂ) {paired : ℝ → ℂ}
    (hpaired : ∀ x ≠ 0, paired x = φ x / (x : ℂ) - φ (-x) / (x : ℂ))
    (ε : ℝ) (hε : 0 < ε) :
    (1 / 2 : ℂ) * (uPlusEps ε φ + uMinusEps ε φ) =
      ∫ x : ℝ in Ioi 0, (↑(x^2 / (x^2 + ε^2)) : ℂ) * paired x := by
  let f := fun x : ℝ =>
    ((x : ℂ) + ε * Complex.I)⁻¹ * φ x + ((x : ℂ) - ε * Complex.I)⁻¹ * φ x
  obtain ⟨hp, hm⟩ := integrable_reg φ ε hε
  have hf : Integrable f := hp.add hm
  have hr : Integrable (fun x => f (-x)) :=
    (Measure.measurePreserving_neg volume).integrable_comp_of_integrable hf
  have hsplit := intervalIntegral.integral_Iic_add_Ioi (b := (0 : ℝ))
    hf.integrableOn hf.integrableOn
  rw [uPlusEps, uMinusEps, ← integral_add hp hm]
  change (1 / 2 : ℂ) * (∫ x, f x) = _
  have hreflect : (∫ x in Iic (0 : ℝ), f x) = ∫ x in Ioi (0 : ℝ), f (-x) := by
    simpa only [neg_zero] using (integral_comp_neg_Ioi (0 : ℝ) f).symm
  rw [← hsplit, hreflect,
    ← integral_add hr.integrableOn hf.integrableOn, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast (mem_Ioi.mp hx).ne'
  have hd : (x : ℂ)^2 + (ε : ℂ)^2 ≠ 0 := by
    exact_mod_cast (show 0 < x^2 + ε^2 by positivity).ne'
  change (1 / 2 : ℂ) * (f (-x) + f x) = _
  simp only [f, ← add_mul, average_reciprocals _ _ hε, Complex.ofReal_neg, neg_sq,
    hpaired x (mem_Ioi.mp hx).ne', Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_add]
  field_simp
  ring

private theorem paired_limits (φ : SchwartzMap ℝ ℂ) :
    ∃ L : ℂ,
      Tendsto (fun ε : ℝ => ∫ x in {x : ℝ | ε ≤ |x|}, φ x / (x : ℂ)) (𝓝[>] 0) (𝓝 L) ∧
      Tendsto (fun ε : ℝ => (1 / 2 : ℂ) * (uPlusEps ε φ + uMinusEps ε φ)) (𝓝[>] 0) (𝓝 L) := by
  let numerator : ℝ → ℂ := fun x => φ x - φ (-x)
  let paired := dslope numerator 0
  have hd : Differentiable ℝ numerator :=
    φ.differentiable.sub (φ.differentiable.comp differentiable_neg)
  have hc : Continuous paired := by
    rw [continuous_iff_continuousAt]
    intro x
    rcases eq_or_ne x 0 with rfl | hx
    · exact continuousAt_dslope_same.mpr hd.differentiableAt
    · exact (continuousAt_dslope_of_ne hx).mpr hd.continuous.continuousAt
  have hpaired (x : ℝ) (hx : x ≠ 0) : paired x = φ x / (x : ℂ) - φ (-x) / (x : ℂ) := by
    change dslope numerator 0 x = _
    rw [dslope_of_ne _ hx, slope, ← sub_div]
    simp [numerator, div_eq_inv_mul, Complex.real_smul]
  have hφ : Integrable (φ : ℝ → ℂ) := φ.integrable
  have hreflect : Integrable (fun x => φ (-x)) :=
    (Measure.measurePreserving_neg volume).integrable_comp_of_integrable hφ
  have hpos {ε : ℝ} (hε : 0 < ε) :
      IntegrableOn (fun x => φ x / (x : ℂ)) (Ici ε) :=
    integrableOn_div_real hφ measurableSet_Ici hε fun x hx => hx.trans (le_abs_self x)
  have hreflectPos {ε : ℝ} (hε : 0 < ε) :
      IntegrableOn (fun x => φ (-x) / (x : ℂ)) (Ici ε) :=
    integrableOn_div_real hreflect measurableSet_Ici hε fun x hx => hx.trans (le_abs_self x)
  have htail : IntegrableOn paired (Ici 1) :=
    (integrableOn_congr_fun (fun x hx => hpaired x (ne_of_gt (zero_lt_one.trans_le hx)))
      measurableSet_Ici).mpr ((hpos zero_lt_one).sub (hreflectPos zero_lt_one))
  have hwhole : IntegrableOn paired (Ici 0) := by
    rw [← Icc_union_Ioi_eq_Ici (zero_le_one : (0 : ℝ) ≤ 1)]
    exact (hc.continuousOn.integrableOn_compact isCompact_Icc).union
      (htail.mono_set Ioi_subset_Ici_self)
  let L := ∫ x in Ici 0, paired x
  have hprimitive := intervalIntegral.continuous_primitive
    (fun a b => hc.intervalIntegrable (μ := volume) a b) 0
  have hlimit : Tendsto (fun ε : ℝ => L - ∫ x in 0..ε, paired x) (𝓝[>] 0) (𝓝 L) := by
    have hcont : ContinuousAt (fun ε : ℝ => L - ∫ x in 0..ε, paired x) 0 :=
      (continuous_const.sub hprimitive).continuousAt
    simpa only [intervalIntegral.integral_same, sub_zero] using
      hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  refine ⟨L, hlimit.congr' ?_, ?_⟩
  · filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with ε hε
    have hεpos : 0 < ε := hε
    have hsplit : {x : ℝ | ε ≤ |x|} = Ici ε ∪ Iic (-ε) := by
      ext x
      change ε ≤ |x| ↔ ε ≤ x ∨ x ≤ -ε
      rw [le_abs, le_neg]
    have hneg : IntegrableOn (fun x => φ x / (x : ℂ)) (Iic (-ε)) :=
      integrableOn_div_real hφ measurableSet_Iic hεpos fun x hx =>
        (le_neg.mp (show x ≤ -ε from hx)).trans (neg_le_abs x)
    have hreflection :
        (∫ x in Iic (-ε), φ x / (x : ℂ)) = -(∫ x in Ici ε, φ (-x) / (x : ℂ)) := by
      rw [← integral_comp_neg_Ioi ε (fun x : ℝ => φ x / (x : ℂ)), integral_Ici_eq_integral_Ioi,
        ← integral_neg]
      simp only [Complex.ofReal_neg, div_neg]
    have htrunc :
        (∫ x in {x : ℝ | ε ≤ |x|}, φ x / (x : ℂ)) = ∫ x in Ici ε, paired x := by
      rw [hsplit, setIntegral_union (Ici_disjoint_Iic.mpr (not_le_of_gt (neg_lt_self hεpos)))
        measurableSet_Iic (hpos hεpos) hneg, hreflection, ← sub_eq_add_neg,
        ← integral_sub (hpos hεpos) (hreflectPos hεpos)]
      exact setIntegral_congr_fun measurableSet_Ici fun x hx =>
        (hpaired x (ne_of_gt (hεpos.trans_le hx))).symm
    rw [htrunc, ← intervalIntegral.integral_Ici_sub_Ici' hwhole
      (hwhole.mono_set (Ici_subset_Ici.mpr hεpos.le))]
    exact sub_sub_cancel _ _
  · change Tendsto _ _ (𝓝 (∫ x in Ici (0 : ℝ), paired x))
    rw [integral_Ici_eq_integral_Ioi]
    have hdom : Tendsto (fun ε : ℝ => ∫ x : ℝ in Ioi 0,
        (↑(x^2 / (x^2 + ε^2)) : ℂ) * paired x) (𝓝[>] 0)
        (𝓝 (∫ x : ℝ in Ioi 0, paired x)) := by
      apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖paired x‖)
      · exact .of_forall fun ε => (show Measurable (fun x : ℝ =>
          (↑(x^2 / (x^2 + ε^2)) : ℂ) * paired x) by fun_prop).aestronglyMeasurable
      · exact .of_forall fun ε => ae_of_all _ fun x => by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          exact mul_le_of_le_one_left (norm_nonneg _)
            (div_le_one_of_le₀ (by nlinarith [sq_nonneg ε]) (by positivity))
      · exact (hwhole.mono_set Ioi_subset_Ici_self).norm
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        have hxs : x^2 ≠ 0 := pow_ne_zero _ (mem_Ioi.mp hx).ne'
        have hquot : ContinuousAt (fun ε : ℝ => x^2 / (x^2 + ε^2)) 0 :=
          continuousAt_const.div (by fun_prop) (by simpa using hxs)
        have hcont : ContinuousAt (fun ε : ℝ =>
            (↑(x^2 / (x^2 + ε^2)) : ℂ) * paired x) 0 :=
          (Complex.continuous_ofReal.continuousAt.comp hquot).mul continuousAt_const
        simpa [hxs] using hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    refine hdom.congr' ?_
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with ε hε
    exact (regularized_pair_eq φ hpaired ε (mem_Ioi.mp hε)).symm

private theorem tendsto_principalValuePairing (φ : SchwartzMap ℝ ℂ) :
    Tendsto (fun ε : ℝ => ∫ x in {x : ℝ | ε ≤ |x|}, φ x / (x : ℂ))
      (𝓝[>] 0) (𝓝 (principalValuePairing φ)) := by
  let re := φ.postcompCLM Complex.reCLM
  let im := φ.postcompCLM Complex.imCLM
  have hRe := Classical.choose_spec (cauchyPrincipalValue_exists re)
  have hIm := Classical.choose_spec (cauchyPrincipalValue_exists im)
  have hReC := Complex.continuous_ofReal.continuousAt.tendsto.comp hRe
  have hImC := Complex.continuous_ofReal.continuousAt.tendsto.comp hIm
  refine (hReC.add (hImC.const_mul Complex.I)).congr' ?_
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with ε hε
  have hs : MeasurableSet {x : ℝ | ε ≤ |x|} := measurableSet_le measurable_const (by fun_prop)
  have hi := integrableOn_div_real φ.integrable hs (mem_Ioi.mp hε) (fun _ hx => hx)
  have heq := setIntegral_re_add_im hi
  change (↑(∫ x in {x : ℝ | ε ≤ |x|}, (φ x / (x : ℂ)).re) : ℂ) +
    (↑(∫ x in {x : ℝ | ε ≤ |x|}, (φ x / (x : ℂ)).im) : ℂ) * Complex.I =
    ∫ x in {x : ℝ | ε ≤ |x|}, φ x / (x : ℂ) at heq
  simpa only [Function.comp_apply, re, im, SchwartzMap.postcompCLM_apply,
    Complex.reCLM_apply, Complex.imCLM_apply, Complex.div_ofReal_re, Complex.div_ofReal_im,
    mul_comm Complex.I] using heq

private theorem tendsto_uPlus (φ : SchwartzMap ℝ ℂ) :
    Tendsto (fun ε : ℝ => uPlusEps ε φ) (𝓝[>] 0) (𝓝 (uPlus φ)) :=
  (Classical.choose_spec
    (Classical.choose_spec exists_temperedDistribution_tendsto_inv_add_mul_I.2)).1 φ

private theorem tendsto_uMinus (φ : SchwartzMap ℝ ℂ) :
    Tendsto (fun ε : ℝ => uMinusEps ε φ) (𝓝[>] 0) (𝓝 (uMinus φ)) :=
  (Classical.choose_spec
    (Classical.choose_spec exists_temperedDistribution_tendsto_inv_add_mul_I.2)).2 φ

/-- **Sokhotski–Plemelj identity and one-sided Fourier transforms.** The boundary distributions
`uPlus = (x + i0)⁻¹` and `uMinus = (x - i0)⁻¹` act on complex-valued Schwartz functions by
`pv(1/x) ∓ iπδ₀`, where the principal value is the limit of symmetric truncations. Their jump
is `-2πiδ₀`. For positive `ε`, the Fourier transforms of the regularized kernels are the
positive and negative half-line densities `-2πi exp(-2πεw)` and `2πi exp(2πεw)`, respectively.
The boundary transforms are `-2πi H(w)` and `2πi H(-w)`, with exact distributional supports
`[0, ∞)` and `(-∞, 0]`, and the principal-value transform is `-iπ sign(w)`.

Here `H = 1_(0,∞)`. Half-line densities are specified by their Lebesgue pairings against every
Schwartz test, so their value at zero does not affect the distributions. Mathlib's Fourier
transform uses `exp(-2πixw)`, related to the source's `exp(-ixξ)` by `ξ = 2πw`; hence the damping
contains `2π`. The distribution pairing is bilinear, with `𝓕 u ψ = u (𝓕 ψ)` and no conjugation.

Source: Lars Hörmander, *The Analysis of Linear Partial Differential Operators I: Distribution
Theory and Fourier Analysis*, 2nd ed., Springer, 2003, Theorem 3.1.11 and Example 7.1.17,
https://doi.org/10.1007/978-3-642-61497-2. -/
public theorem sokhotskiPlemelj_and_fourier :
    ∃ pv : TemperedDistribution ℝ ℂ,
      (∀ φ : SchwartzMap ℝ ℂ,
        pv φ = principalValuePairing φ ∧
        Tendsto (fun ε : ℝ => ∫ x in {x : ℝ | ε ≤ |x|}, φ x / (x : ℂ))
          (nhdsWithin 0 (Ioi 0)) (nhds (pv φ)) ∧
        Tendsto (fun ε : ℝ => uPlusEps ε φ)
          (nhdsWithin 0 (Ioi 0)) (nhds (uPlus φ)) ∧
        Tendsto (fun ε : ℝ => uMinusEps ε φ)
          (nhdsWithin 0 (Ioi 0)) (nhds (uMinus φ))) ∧
      uPlus = pv - ((π : ℂ) * Complex.I) • TemperedDistribution.delta (0 : ℝ) ∧
      uMinus = pv + ((π : ℂ) * Complex.I) • TemperedDistribution.delta (0 : ℝ) ∧
      uPlus - uMinus = (-(2 * (π : ℂ) * Complex.I)) •
        TemperedDistribution.delta (0 : ℝ) ∧
      (∀ ψ : SchwartzMap ℝ ℂ,
        (𝓕 uPlus) ψ = -(2 * (π : ℂ) * Complex.I) * (∫ w in Ioi (0 : ℝ), ψ w)) ∧
      (∀ ψ : SchwartzMap ℝ ℂ,
        (𝓕 uMinus) ψ = (2 * (π : ℂ) * Complex.I) * (∫ w in Iio (0 : ℝ), ψ w)) ∧
      Distribution.dsupport (fun φ : SchwartzMap ℝ ℂ => (𝓕 uPlus) φ) = Ici (0 : ℝ) ∧
      Distribution.dsupport (fun φ : SchwartzMap ℝ ℂ => (𝓕 uMinus) φ) = Iic (0 : ℝ) ∧
      (∀ ψ : SchwartzMap ℝ ℂ,
        (𝓕 pv) ψ = -((π : ℂ) * Complex.I) *
          (∫ w : ℝ, (Real.sign w : ℂ) * ψ w)) ∧
      (∀ ε : ℝ, 0 < ε →
        ∃ uPlusε uMinusε : TemperedDistribution ℝ ℂ,
          (∀ φ : SchwartzMap ℝ ℂ, uPlusε φ = uPlusEps ε φ) ∧
          (∀ φ : SchwartzMap ℝ ℂ, uMinusε φ = uMinusEps ε φ) ∧
          (∀ ψ : SchwartzMap ℝ ℂ,
            (𝓕 uPlusε) ψ = -(2 * (π : ℂ) * Complex.I) *
              (∫ w in Ioi (0 : ℝ), (Real.exp (-2 * π * ε * w) : ℂ) * ψ w)) ∧
          (∀ ψ : SchwartzMap ℝ ℂ,
            (𝓕 uMinusε) ψ = (2 * (π : ℂ) * Complex.I) *
              (∫ w in Iio (0 : ℝ), (Real.exp (2 * π * ε * w) : ℂ) * ψ w))) := by
  let pv : TemperedDistribution ℝ ℂ := (1 / 2 : ℂ) • (uPlus + uMinus)
  have hjump := cauchyBoundary_sub_eq_delta tendsto_uPlus tendsto_uMinus
  refine ⟨pv, ?_, ?_, ?_, hjump, uPlus_fourier_apply tendsto_uPlus,
    uMinus_fourier_apply tendsto_uMinus, uPlus_fourier_dsupport tendsto_uPlus,
    uMinus_fourier_dsupport tendsto_uMinus,
    cauchyBoundary_mean_fourier_apply tendsto_uPlus tendsto_uMinus, exists_cauchyKernels_fourier⟩
  · intro φ
    obtain ⟨L, hcut, havg⟩ := paired_limits φ
    have hmean : Tendsto (fun ε : ℝ => (1 / 2 : ℂ) * (uPlusEps ε φ + uMinusEps ε φ))
        (𝓝[>] 0) (𝓝 (pv φ)) :=
      ((tendsto_uPlus φ).add (tendsto_uMinus φ)).const_mul (1 / 2 : ℂ)
    have heq := tendsto_nhds_unique hmean havg
    exact ⟨heq.trans (tendsto_nhds_unique hcut (tendsto_principalValuePairing φ)),
      heq ▸ hcut, tendsto_uPlus φ, tendsto_uMinus φ⟩
  · ext φ
    have hφ := congrArg (fun f : TemperedDistribution ℝ ℂ => f φ) hjump
    change uPlus φ - uMinus φ = -(2 * (π : ℂ) * Complex.I) *
      TemperedDistribution.delta (0 : ℝ) φ at hφ
    change uPlus φ = (1 / 2 : ℂ) * (uPlus φ + uMinus φ) -
      ((π : ℂ) * Complex.I) * TemperedDistribution.delta (0 : ℝ) φ
    linear_combination (1 / 2 : ℂ) * hφ
  · ext φ
    have hφ := congrArg (fun f : TemperedDistribution ℝ ℂ => f φ) hjump
    change uPlus φ - uMinus φ = -(2 * (π : ℂ) * Complex.I) *
      TemperedDistribution.delta (0 : ℝ) φ at hφ
    change uMinus φ = (1 / 2 : ℂ) * (uPlus φ + uMinus φ) +
      ((π : ℂ) * Complex.I) * TemperedDistribution.delta (0 : ℝ) φ
    linear_combination -(1 / 2 : ℂ) * hφ

end

end MathlibExt.Analysis.Distribution.SokhotskiPlemeljWanted
