/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Meromorphic.Divisor
public import MathlibExt.Analysis.Complex.WindingNumber
public import MathlibExt.Topology.Inside
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import MathlibExt.Analysis.Complex.ArgumentPrincipleCurve

/-!
# Variation of the argument on a Jordan contour

Let `Γ` be a positively oriented piecewise `C¹` Jordan curve in `ℂ` with bounded complementary
component `D`, and let `f` be meromorphic on an open neighbourhood of `D ∪ Γ`, holomorphic and
nonzero on `Γ`. Then the winding number of `f ∘ Γ` about `0` is `Z - P`, the numbers of zeros
and poles in `D` counted with multiplicity; it equals `(2πi)⁻¹ ∮_Γ f'/f` and the net variation
`(θ(1) - θ(0)) / 2π` of a continuous argument `θ` along `f ∘ Γ`, while traversing `Γ` in reverse
negates both the integral and the winding number.

## Main results

* `MeromorphicOn.windingNumber_image_eq_zeros_sub_poles`: the variation of the argument on a
  Jordan contour.

## Proof helpers (all `private`)

* `MeromorphicOn.extend_mem_range`
* `MeromorphicOn.extend_image_path`
* `MeromorphicOn.subdivision_data`
* `MeromorphicOn.continuousOn_logDeriv`
* `MeromorphicOn.meromorphicOrderAt_of_reg`
* `MeromorphicOn.hasDerivAt_comp_extend`
* `MeromorphicOn.windingNumber_image_eq_integral`
* `MeromorphicOn.intervalIntegrable_logDeriv_mul_deriv`
* `MeromorphicOn.mul_exp_neg_mul_exp`
* `MeromorphicOn.image_path_eq_of_integral`
* `MeromorphicOn.exists_continuous_argument`

Source: K. J. Åström and R. M. Murray, *Feedback Systems: An Introduction for Scientists and
Engineers*, 2nd ed., Princeton University Press, 2021,
[electronic edition v3.0i](https://www.cds.caltech.edu/~murray/books/AM08/pdf/fbs-public_03Oct18.pdf),
§10.2, Theorem 10.3, p. 10-12.
-/

set_option autoImplicit false

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped Interval Real

namespace MeromorphicOn

/-- Every value of the extension of a path lies on the path. -/
private theorem extend_mem_range {x y : ℂ} (γ : Path x y) (t : ℝ) :
    γ.extend t ∈ range γ := by
  rw [← γ.extend_range]
  exact mem_range_self t

/-- The extension of an image path is the composition of the map with the extension. -/
private theorem extend_image_path {x y : ℂ} {γ : Path x y} {f : ℂ → ℂ}
    (h : ContinuousOn f (range γ)) : (γ.map' h).extend = f ∘ γ.extend := by
  funext t
  simp only [Function.comp_apply]
  rcases le_total t 0 with ht | ht
  · rw [Path.extend_of_le_zero _ ht, Path.extend_of_le_zero _ ht]
  · rcases le_total 1 t with ht1 | ht1
    · rw [Path.extend_of_one_le _ ht1, Path.extend_of_one_le _ ht1]
    · have htIcc : t ∈ Icc (0 : ℝ) 1 := ⟨ht, ht1⟩
      rw [Path.extend_apply _ htIcc, Path.extend_apply _ htIcc]
      rfl

/-- Subdivision data of a piecewise `C¹` path: off the countable set of subdivision points the
extension is differentiable with continuous derivative, and the derivative is integrable. -/
private theorem subdivision_data {x y : ℂ} {γ : Path x y} (hγ : γ.IsPiecewiseC1) :
    ∃ (n : ℕ) (p : ℕ → ℝ), (range p).Countable ∧ p 0 = 0 ∧ p n = 1 ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, t ∉ range p →
        HasDerivAt γ.extend (deriv γ.extend t) t ∧ ContinuousAt (deriv γ.extend) t) ∧
      IntervalIntegrable (deriv γ.extend) volume 0 1 := by
  classical
  obtain ⟨n, p, hp, hp0, hp1, hpC⟩ := hγ
  refine ⟨n, p, countable_range p, hp0, hp1, fun t ht htp => ?_, ?_⟩
  · have hex : ∃ j, t < p j := ⟨n, by simpa [hp1] using ht.2⟩
    have hj : t < p (Nat.find hex) := Nat.find_spec hex
    have hjpos : 0 < Nat.find hex := Nat.pos_of_ne_zero fun h => by
      rw [h, hp0] at hj
      exact lt_asymm hj ht.1
    have hjn : Nat.find hex ≤ n := Nat.find_min' hex (by simpa [hp1] using ht.2)
    have hprev : Nat.find hex - 1 < Nat.find hex := Nat.sub_lt hjpos zero_lt_one
    have hk : Nat.find hex - 1 < n := hprev.trans_le hjn
    have htk : t ∈ Ioo (p (Nat.find hex - 1)) (p (Nat.find hex - 1 + 1)) := by
      refine ⟨(not_lt.mp (Nat.find_min hex hprev)).lt_of_ne (fun h => htp ⟨_, h⟩), ?_⟩
      simpa only [Nat.sub_add_cancel hjpos] using hj
    let k := Nat.find hex - 1
    have hC : ContDiffOn ℝ 1 γ.extend (Ioo (p k) (p (k + 1))) :=
      (hpC k hk).mono Ioo_subset_Icc_self
    have hnhds : Ioo (p k) (p (k + 1)) ∈ 𝓝 t := isOpen_Ioo.mem_nhds htk
    exact ⟨((hC.differentiableOn one_ne_zero).differentiableAt hnhds).hasDerivAt,
      (hC.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).continuousAt hnhds⟩
  · have : IntervalIntegrable (deriv γ.extend) volume (p 0) (p n) :=
      IntervalIntegrable.trans_iterate fun k hk => by
        rcases (hp (Nat.le_succ k)).lt_or_eq with hlt | heq
        · refine (((hpC k hk).continuousOn_derivWithin (uniqueDiffOn_Icc hlt) le_rfl
            ).intervalIntegrable_of_Icc hlt.le).congr_uIoo fun u hu => ?_
          rw [uIoo_of_le hlt.le] at hu
          exact derivWithin_of_mem_nhds (Icc_mem_nhds hu.1 hu.2)
        · rw [heq]
    rwa [hp0, hp1] at this

/-- The logarithmic derivative of `f` is continuous on the contour. -/
private theorem continuousOn_logDeriv {x : ℂ} {γ : Path x x} {f : ℂ → ℂ}
    (hreg : ∀ z ∈ range γ, AnalyticAt ℂ f z ∧ f z ≠ 0) :
    ContinuousOn (logDeriv f) (range γ) := fun z hz => by
  obtain ⟨han, hne⟩ := hreg z hz
  exact ((AnalyticAt.deriv han).continuousAt.div han.continuousAt hne).continuousWithinAt

/-- On the contour, `f` has meromorphic order zero. -/
private theorem meromorphicOrderAt_of_reg {x : ℂ} {γ : Path x x} {f : ℂ → ℂ}
    (hreg : ∀ z ∈ range γ, AnalyticAt ℂ f z ∧ f z ≠ 0) {z : ℂ} (hz : z ∈ range γ) :
    meromorphicOrderAt f z = 0 := by
  obtain ⟨han, hne⟩ := hreg z hz
  simp [han.meromorphicOrderAt_eq, (han.analyticOrderAt_eq_zero).mpr hne]

/-- Chain rule for `f` composed with the extension of a path. -/
private theorem hasDerivAt_comp_extend {x y : ℂ} {γ : Path x y} {f : ℂ → ℂ} {t : ℝ}
    (hγt : HasDerivAt γ.extend (deriv γ.extend t) t)
    (hft : AnalyticAt ℂ f (γ.extend t)) :
    HasDerivAt (f ∘ γ.extend) (deriv γ.extend t * deriv f (γ.extend t)) t := by
  have h := (hft.differentiableAt.hasDerivAt).scomp t hγt
  rwa [smul_eq_mul] at h

/-- The winding number of the image path is the logarithmic integral along the contour. -/
private theorem windingNumber_image_eq_integral {x : ℂ} {γ : Path x x} {f : ℂ → ℂ}
    (hγ : γ.IsPiecewiseC1) (hreg : ∀ z ∈ range γ, AnalyticAt ℂ f z ∧ f z ≠ 0)
    (h : ContinuousOn f (range γ)) :
    Complex.windingNumber (γ.map' h) 0 =
      (2 * π * I)⁻¹ * ∫ᶜ z in γ, logDeriv f z • ContinuousLinearMap.id ℂ ℂ := by
  simp only [Complex.windingNumber, curveIntegral_eq_intervalIntegral_deriv, smul_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul, sub_zero]
  congr 1
  refine intervalIntegral.integral_congr_ae ?_
  obtain ⟨n, p, hpcount, -, hp1, hdata, -⟩ := subdivision_data hγ
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (hpcount.measure_zero volume)] with t ht
  intro hmem
  rw [uIoc_of_le zero_le_one] at hmem
  have ht1 : t ≠ 1 := fun h => ht ⟨n, hp1.trans h.symm⟩
  have htIoo : t ∈ Ioo (0 : ℝ) 1 := ⟨hmem.1, lt_of_le_of_ne hmem.2 ht1⟩
  obtain ⟨hγt, -⟩ := hdata t htIoo ht
  have hmem_t : γ.extend t ∈ range γ := extend_mem_range γ t
  have han : AnalyticAt ℂ f (γ.extend t) := (hreg _ hmem_t).1
  have hderiv := (hasDerivAt_comp_extend hγt han).deriv
  rw [extend_image_path h, Function.comp_apply, hderiv, logDeriv_apply, div_eq_inv_mul]
  ring

/-- The logarithmic integrand along the contour is integrable. -/
private theorem intervalIntegrable_logDeriv_mul_deriv {x : ℂ} {γ : Path x x} {f : ℂ → ℂ}
    (hγ : γ.IsPiecewiseC1) (hreg : ∀ z ∈ range γ, AnalyticAt ℂ f z ∧ f z ≠ 0) :
    IntervalIntegrable (fun t => logDeriv f (γ.extend t) * deriv γ.extend t) volume 0 1 := by
  obtain ⟨-, -, -, -, -, -, hI⟩ := subdivision_data hγ
  exact hI.continuousOn_mul ((continuousOn_logDeriv hreg).comp γ.continuous_extend.continuousOn
    fun t _ => extend_mem_range γ t)

/-- Recovering a factor from a twisted product with inverse exponentials. -/
private theorem mul_exp_neg_mul_exp (a b : ℂ) :
    (Complex.exp (-a) * b) * Complex.exp a = b := by
  have h : Complex.exp (-a) * Complex.exp a = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  linear_combination b * h

/-- The image path is recovered from its logarithmic primitive. -/
private theorem image_path_eq_of_integral {x : ℂ} {γ : Path x x} {f : ℂ → ℂ}
    (hγ : γ.IsPiecewiseC1) (hreg : ∀ z ∈ range γ, AnalyticAt ℂ f z ∧ f z ≠ 0)
    (h : ContinuousOn f (range γ)) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    (γ.map' h).extend u = (γ.map' h).extend 0 *
      Complex.exp (∫ s in (0 : ℝ)..u, logDeriv f (γ.extend s) * deriv γ.extend s) := by
  obtain ⟨n, p, hpcount, hp0, hp1, hdata, -⟩ := subdivision_data hγ
  have hφ : ContinuousOn (logDeriv f) (range γ) := continuousOn_logDeriv hreg
  have hφt : Continuous fun s => logDeriv f (γ.extend s) :=
    hφ.comp_continuous γ.continuous_extend fun s => extend_mem_range γ s
  have hI : IntervalIntegrable (fun s => logDeriv f (γ.extend s) * deriv γ.extend s) volume 0 1 :=
    intervalIntegrable_logDeriv_mul_deriv hγ hreg
  have hderiv : ∀ t ∈ Ioo (0 : ℝ) u \ range p,
      HasDerivAt (fun b => Complex.exp (-(∫ s in (0 : ℝ)..b,
        logDeriv f (γ.extend s) * deriv γ.extend s)) * (γ.map' h).extend b) 0 t := by
    intro t ht
    have ht1 : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1.1, ht.1.2.trans_le hu.2⟩
    obtain ⟨hγt, hγt'⟩ := hdata t ht1 ht.2
    have hmem_t : γ.extend t ∈ range γ := extend_mem_range γ t
    have han : AnalyticAt ℂ f (γ.extend t) := (hreg _ hmem_t).1
    have hmeas : StronglyMeasurableAtFilter
        (fun s => logDeriv f (γ.extend s) * deriv γ.extend s) (𝓝 t) := by
      refine ⟨Ioo 0 1, isOpen_Ioo.mem_nhds ht1, ?_⟩
      have hdef := hI.def'
      rw [uIoc_of_le zero_le_one] at hdef
      exact (hdef.mono_set Ioo_subset_Ioc_self).aestronglyMeasurable
    have hLt : HasDerivAt (fun b : ℝ => ∫ s in (0 : ℝ)..b,
        logDeriv f (γ.extend s) * deriv γ.extend s)
        (logDeriv f (γ.extend t) * deriv γ.extend t) t :=
      intervalIntegral.integral_hasDerivAt_right
        (hI.mono_set (uIcc_subset_uIcc left_mem_uIcc (mem_uIcc_of_le ht1.1.le ht1.2.le)))
        hmeas (hφt.continuousAt.mul hγt')
    have hηt : HasDerivAt (γ.map' h).extend (deriv γ.extend t * deriv f (γ.extend t)) t := by
      rw [extend_image_path h]
      exact hasDerivAt_comp_extend hγt han
    refine (hLt.neg.cexp.mul hηt).congr_deriv ?_
    simp only [logDeriv_apply]
    rw [extend_image_path h, Function.comp_apply]
    have hne : f (γ.extend t) ≠ 0 := (hreg _ hmem_t).2
    field_simp
    ring
  have hLc : ContinuousOn (fun b : ℝ => ∫ s in (0 : ℝ)..b,
      logDeriv f (γ.extend s) * deriv γ.extend s) (Icc 0 1) := by
    have h := intervalIntegral.continuousOn_primitive_interval' hI left_mem_uIcc
    rwa [uIcc_of_le zero_le_one] at h
  have hsub : Icc (0 : ℝ) u ⊆ Icc (0 : ℝ) 1 := fun t ht => ⟨ht.1, ht.2.trans hu.2⟩
  have hcont : ContinuousOn (fun b => Complex.exp (-(∫ s in (0 : ℝ)..b,
      logDeriv f (γ.extend s) * deriv γ.extend s)) * (γ.map' h).extend b) (Icc 0 u) :=
    (Complex.continuous_exp.comp_continuousOn (hLc.mono hsub).neg).mul
      (γ.map' h).continuous_extend.continuousOn
  have hftc := integral_eq_of_hasDerivAt_off_countable_of_le _ _ hu.1
    hpcount hcont hderiv intervalIntegrable_const
  simp only [intervalIntegral.integral_zero] at hftc
  have hFeq : (fun b => Complex.exp (-(∫ s in (0 : ℝ)..b,
      logDeriv f (γ.extend s) * deriv γ.extend s)) * (γ.map' h).extend b) u =
      (fun b => Complex.exp (-(∫ s in (0 : ℝ)..b,
        logDeriv f (γ.extend s) * deriv γ.extend s)) * (γ.map' h).extend b) 0 :=
    sub_eq_zero.mp hftc.symm
  simp only [intervalIntegral.integral_same, neg_zero, Complex.exp_zero, one_mul] at hFeq
  calc (γ.map' h).extend u
      = (Complex.exp (-(∫ s in (0 : ℝ)..u, logDeriv f (γ.extend s) * deriv γ.extend s)) *
          (γ.map' h).extend u) *
          Complex.exp (∫ s in (0 : ℝ)..u, logDeriv f (γ.extend s) * deriv γ.extend s) :=
        (mul_exp_neg_mul_exp _ _).symm
    _ = (γ.map' h).extend 0 *
          Complex.exp (∫ s in (0 : ℝ)..u, logDeriv f (γ.extend s) * deriv γ.extend s) := by
        rw [hFeq]

/-- A continuous argument exists along the image path, with net variation the winding number. -/
private theorem exists_continuous_argument {x : ℂ} {γ : Path x x} {f : ℂ → ℂ}
    (hγ : γ.IsPiecewiseC1) (hreg : ∀ z ∈ range γ, AnalyticAt ℂ f z ∧ f z ≠ 0)
    (h : ContinuousOn f (range γ)) {m : ℤ}
    (hW : Complex.windingNumber (γ.map' h) 0 = (m : ℂ)) :
    ∃ θ : C(unitInterval, ℝ), (∀ t, (γ.map' h) t = ‖(γ.map' h) t‖ • exp ((θ t : ℂ) * I)) ∧
      (((θ 1 - θ 0) / (2 * π) : ℝ) : ℂ) = Complex.windingNumber (γ.map' h) 0 := by
  have hx : x ∈ range γ := Path.source_mem_range γ
  have hfx : f x ≠ 0 := (hreg x hx).2
  have hmap0 : (γ.map' h) 0 = f x := by
    change f (γ 0) = f x
    rw [Path.source]
  have hη0 : (γ.map' h) 0 ≠ 0 := by
    rw [hmap0]
    exact hfx
  have hmem : (γ.map' h) 0 / ‖(γ.map' h) 0‖ ∈ Metric.sphere (0 : ℂ) 1 := by
    rw [Metric.mem_sphere, dist_eq_norm, sub_zero, norm_div]
    have hden : ‖(((‖(γ.map' h) 0‖ : ℝ)) : ℂ)‖ = |‖(γ.map' h) 0‖| := RCLike.norm_ofReal _
    rw [hden, abs_norm]
    exact div_self (norm_ne_zero_iff.mpr hη0)
  rw [← Complex.range_exp_mul_I] at hmem
  obtain ⟨α, hα⟩ := hmem
  have hα' : Complex.exp ((α : ℂ) * I) = (γ.map' h) 0 / ‖(γ.map' h) 0‖ := hα
  have hI : IntervalIntegrable (fun s => logDeriv f (γ.extend s) * deriv γ.extend s) volume 0 1 :=
    intervalIntegrable_logDeriv_mul_deriv hγ hreg
  have hLc : ContinuousOn (fun b : ℝ => ∫ s in (0 : ℝ)..b,
      logDeriv f (γ.extend s) * deriv γ.extend s) (Icc 0 1) := by
    have h := intervalIntegral.continuousOn_primitive_interval' hI left_mem_uIcc
    rwa [uIcc_of_le zero_le_one] at h
  refine ⟨⟨fun t : unitInterval => α + (∫ s in (0 : ℝ)..(t : ℝ),
    logDeriv f (γ.extend s) * deriv γ.extend s).im, ?_⟩, ?_, ?_⟩
  · exact continuous_const.add (Complex.continuous_im.comp
      (hLc.comp_continuous continuous_subtype_val fun t => t.2))
  · intro t
    have hu : (t : ℝ) ∈ Icc (0 : ℝ) 1 := t.2
    have h5b := image_path_eq_of_integral hγ hreg h hu
    have he0 : (γ.map' h).extend 0 = f x := Path.extend_zero _
    have hex : (γ.map' h) t = (γ.map' h).extend (t : ℝ) := (Path.extend_extends' _ t).symm
    have hηt : (γ.map' h) t = f x * Complex.exp (∫ s in (0 : ℝ)..(t : ℝ),
        logDeriv f (γ.extend s) * deriv γ.extend s) := by
      rw [hex, h5b, he0]
    have hnorm : ‖(γ.map' h) t‖ =
        ‖f x‖ * Real.exp (∫ s in (0 : ℝ)..(t : ℝ),
          logDeriv f (γ.extend s) * deriv γ.extend s).re := by
      rw [hηt, norm_mul, Complex.norm_exp]
    have hαx : Complex.exp ((α : ℂ) * I) = f x / ‖f x‖ := by
      rw [hα', hmap0]
    have hnx : ((‖f x‖ : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast norm_ne_zero_iff.mpr hfx
    have hfx_eq : f x = ‖f x‖ * Complex.exp ((α : ℂ) * I) := by
      rw [hαx]
      exact (mul_div_cancel₀ _ hnx).symm
    have hexp_id : ∀ L : ℂ, Complex.exp ((α : ℂ) * I) * Complex.exp L =
        Complex.exp ((L.re : ℝ) : ℂ) * Complex.exp (((α : ℂ) + (L.im : ℂ)) * I) := by
      intro L
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      conv_lhs => rw [← Complex.re_add_im L]
      ring
    change (γ.map' h) t = ‖(γ.map' h) t‖ • exp (((α + (∫ s in (0 : ℝ)..(t : ℝ),
      logDeriv f (γ.extend s) * deriv γ.extend s).im : ℝ) : ℂ) * I)
    conv_lhs => rw [hηt, hfx_eq]
    rw [hnorm, Complex.real_smul]
    push_cast
    rw [mul_assoc, mul_assoc, hexp_id]
  · have c1 : ((1 : unitInterval) : ℝ) = 1 := rfl
    have c0 : ((0 : unitInterval) : ℝ) = 0 := rfl
    have hL1 : (∫ s in (0 : ℝ)..(1 : ℝ), logDeriv f (γ.extend s) * deriv γ.extend s) =
        2 * π * I * Complex.windingNumber (γ.map' h) 0 := by
      have hB := windingNumber_image_eq_integral hγ hreg h
      have hIγ : (∫ s in (0 : ℝ)..(1 : ℝ), logDeriv f (γ.extend s) * deriv γ.extend s) =
          ∫ᶜ z in γ, logDeriv f z • ContinuousLinearMap.id ℂ ℂ := by
        rw [curveIntegral_eq_intervalIntegral_deriv]
        simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
      have h2pi : (2 * π * I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
      rw [hIγ, hB, ← mul_assoc, mul_inv_cancel₀ h2pi, one_mul]
    have him : (2 * π * I * (m : ℂ)).im = 2 * π * (m : ℝ) := by
      have e : (2 * π * I * (m : ℂ)) = ((2 * π * (m : ℝ) : ℝ) : ℂ) * I := by
        push_cast
        ring
      rw [e]
      simp [Complex.mul_im]
    have hpi : (2 * π : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
    change ((((α + (∫ s in (0 : ℝ)..((1 : unitInterval) : ℝ),
      logDeriv f (γ.extend s) * deriv γ.extend s).im) -
      (α + (∫ s in (0 : ℝ)..((0 : unitInterval) : ℝ),
        logDeriv f (γ.extend s) * deriv γ.extend s).im)) / (2 * π) : ℝ) : ℂ) =
      Complex.windingNumber (γ.map' h) 0
    rw [c1, c0, intervalIntegral.integral_same]
    simp only [Complex.zero_im, add_zero, add_sub_cancel_left]
    rw [hL1, hW, him, mul_div_cancel_left₀ _ hpi, Complex.ofReal_intCast]

/-- **Variation of the argument on a Jordan contour.** Let $\Gamma$ be a positively oriented,
piecewise $C^1$ Jordan curve in $\mathbb C$, and let $D$ be its bounded complementary component.
Suppose $f$ is meromorphic on an open neighbourhood of $D\cup\Gamma$ and is holomorphic and
nonzero on $\Gamma$. Write $Z$ and $P$ for the numbers of zeros and poles in $D$, counted with
multiplicity. The winding number of $f\circ\Gamma$ about $0$ is $Z-P$. It equals both
$\frac{1}{2\pi i}\oint_\Gamma f'(z)/f(z)\,dz$ and $\frac{\theta(1)-\theta(0)}{2\pi}$ for a
continuous argument $\theta$ along $f\circ\Gamma$ on $[0,1]$. Traversing the contour in reverse
gives $P-Z$ instead.

Source: K. J. Åström and R. M. Murray, *Feedback Systems: An Introduction for Scientists and
Engineers*, 2nd ed., Princeton University Press, 2021,
[electronic edition v3.0i](https://www.cds.caltech.edu/~murray/books/AM08/pdf/fbs-public_03Oct18.pdf),
§10.2, Theorem 10.3, p. 10-12. -/
public theorem windingNumber_image_eq_zeros_sub_poles {Ω : Set ℂ} (hΩ : IsOpen Ω)
    {f : ℂ → ℂ} (hf : MeromorphicOn f Ω) {x : ℂ} {γ : Path x x} (hγ : γ.IsPiecewiseC1)
    (hsimple : InjOn γ (Iio 1)) (hpos : ∀ z ∈ (range γ).inside, windingNumber γ z = 1)
    (hmem : (range γ).inside ∪ range γ ⊆ Ω)
    (hreg : ∀ z ∈ range γ, AnalyticAt ℂ f z ∧ f z ≠ 0) :
    let η := γ.map' (f := f) (fun z hz => (hreg z hz).1.continuousAt.continuousWithinAt)
    let D := (range γ).inside
    let Z := ∑ᶠ z ∈ D, (divisor f Ω)⁺ z
    let P := ∑ᶠ z ∈ D, (divisor f Ω)⁻ z
    let integral := fun (δ : Path x x) =>
      (2 * π * I)⁻¹ * ∫ᶜ z in δ, logDeriv f z • ContinuousLinearMap.id ℂ ℂ
    windingNumber η 0 = ((Z - P : ℤ) : ℂ) ∧ integral γ = windingNumber η 0 ∧
      (∃ θ : C(unitInterval, ℝ), (∀ t, η t = ‖η t‖ • exp ((θ t : ℂ) * I)) ∧
        (((θ 1 - θ 0) / (2 * π) : ℝ) : ℂ) = windingNumber η 0) ∧
      integral γ.symm = -integral γ ∧ windingNumber η.symm 0 = -windingNumber η 0
    := by
  have hγΩ : range γ ⊆ Ω := fun z hz => hmem (Or.inr hz)
  have hinsΩ : (range γ).inside ⊆ Ω := fun z hz => hmem (Or.inl hz)
  have hγf : ∀ z ∈ range γ, meromorphicOrderAt f z = 0 :=
    fun z hz => meromorphicOrderAt_of_reg hreg hz
  obtain ⟨-, hAP⟩ := argument_principle hΩ hf hγ hsimple hpos hγΩ hinsΩ hγf
  have hcont : ContinuousOn f (range γ) :=
    fun z hz => (hreg z hz).1.continuousAt.continuousWithinAt
  have hWη := windingNumber_image_eq_integral hγ hreg hcont
  have hD : (2 * π * I)⁻¹ * ∫ᶜ z in γ.symm, logDeriv f z • ContinuousLinearMap.id ℂ ℂ =
      -((2 * π * I)⁻¹ * ∫ᶜ z in γ, logDeriv f z • ContinuousLinearMap.id ℂ ℂ) := by
    rw [curveIntegral_symm, mul_neg]
  exact ⟨hWη.trans hAP, hWη.symm, exists_continuous_argument hγ hreg hcont (hWη.trans hAP), hD,
    Complex.windingNumber_symm _ _⟩

end MeromorphicOn
