/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.MellinInverseKernelTimesTransforms
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Oesterlé's residue bound (3.4.8)

For `σ > 1` and `x > 0`, with `L = log x`,
`∫_σ x^s (s/(s - 1)) (s - 1/2)^{-3} ds/(2πi)` is `8x - x^{1/2} (L + 4)²/2` for `x ≥ 1` and `0` for
`x ≤ 1`; in particular it is at most `8x`.

## Proof

`s/(s - 1)` is the transform of `ν = δ_1 + λ_{[1, ∞)}`, so by
`MetaMathlibExt.mellinInv_prod_transform_mul` the integral is `K(y) + ∫_1^∞ K(y t) dt`, `y = 1/x`,
where `K` is Lemme 1's kernel for `(s - 1/2)^{-3}`: `K(z) = z^{-1/2} (log z)²/2` for `z ≤ 1` and
`0` for `z ≥ 1`. An explicit antiderivative evaluates the integral.
-/

@[expose] public section

namespace MetaMathlibExt

open Complex MeasureTheory Set
open scoped ComplexOrder

namespace OesterleResidueBoundEight

/-- The measure `ν = δ_1 + λ_{[1, ∞)}` on `ℝ`, the unit mass at `1` plus Lebesgue measure on
`[1, ∞)`. -/
noncomputable def nu : Measure ℝ := Measure.dirac 1 + volume.restrict (Ici 1)

/-- The restriction of `ν` to `(0, ∞)` is `δ_1 + λ_{(1, ∞)}`. -/
theorem nu_restrict : nu.restrict (Ioi 0) = Measure.dirac 1 + volume.restrict (Ioi 1) := by
  rw [nu, Measure.restrict_add, Measure.restrict_eq_self_of_ae_mem
    ((ae_dirac_iff measurableSet_Ioi).2 one_pos), Measure.restrict_restrict measurableSet_Ioi,
    show Ioi (0 : ℝ) ∩ Ici 1 = Ici 1 by
      ext t; simp only [mem_inter_iff, mem_Ioi, mem_Ici]
      exact ⟨fun h => h.2, fun h => ⟨one_pos.trans_le h, h⟩⟩]
  exact congrArg _ (Measure.restrict_congr_set Ioi_ae_eq_Ici.symm)

/-- For `σ > 1`, `t ↦ t^{-σ}` is integrable on `(0, ∞)` for `ν`. -/
theorem integrableOn_nu {σ : ℝ} (hσ : 1 < σ) :
    IntegrableOn (fun t : ℝ => t ^ (-σ)) (Ioi 0) nu := by
  rw [IntegrableOn, nu_restrict]
  exact (integrable_dirac eNorm_lt_top).add_measure
    (integrableOn_Ioi_rpow_of_lt (by linarith) one_pos)

/-- The transform of `ν`: `ν̂(s) = ∫_{(0, ∞)} t^{-s} dν(t) = s/(s - 1)` for `Re s > 1`. -/
theorem transform_nu {s : ℂ} (hs : 1 < s.re) :
    ∫ t in Ioi 0, (t : ℂ) ^ (-s) ∂nu = s / (s - 1) := by
  have hint : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-s)) (Ioi 1) :=
    integrableOn_Ioi_cpow_of_lt (by simp; linarith) one_pos
  rw [nu_restrict, integral_add_measure (integrable_dirac eNorm_lt_top) hint, integral_dirac,
    integral_Ioi_cpow_of_lt (by simp; linarith) one_pos]
  have hs1 : s - 1 ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith
  have hs1' : -s + 1 ≠ 0 := fun h => hs1 (by linear_combination -h)
  simp only [ofReal_one, one_cpow]
  field_simp
  ring

/-- For `σ > 1`, the kernel `(s/(s - 1)) (s - 1/2)^{-3}` is integrable on the line `Re s = σ`:
`y ↦ G(σ + iy)` is integrable on `ℝ`. -/
theorem integrable_div_sub_one_mul_inv_sub_half_pow_three {σ : ℝ} (hσ : 1 < σ) :
    Integrable fun y : ℝ => ((σ : ℂ) + y * I) / ((σ : ℂ) + y * I - 1) *
      (((σ : ℂ) + y * I - 1 / 2) ^ 3)⁻¹ := by
  have h3 : Integrable fun y : ℝ => (((σ : ℂ) + y * I - 1 / 2) ^ 3)⁻¹ := by
    simpa using (MellinInversePowerOfLinear.integrable_inv_sub_pow_vertical
      (m := 3) (a := 1 / 2) (σ := σ) (by norm_num) (by linarith))
  refine h3.bdd_mul (c := 1 + 1 / (σ - 1))
    (by fun_prop : Measurable fun y : ℝ =>
      ((σ : ℂ) + y * I) / ((σ : ℂ) + y * I - 1)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => ?_)
  have hne : (σ : ℂ) + y * I - 1 ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith
  have hre : σ - 1 ≤ ‖(σ : ℂ) + y * I - 1‖ := by
    have h := Complex.abs_re_le_norm ((σ : ℂ) + y * I - 1)
    have hr : ((σ : ℂ) + y * I - 1).re = σ - 1 := by simp
    rw [hr, abs_of_pos (by linarith)] at h
    exact h
  rw [show ((σ : ℂ) + y * I) / ((σ : ℂ) + y * I - 1) = 1 + 1 / ((σ : ℂ) + y * I - 1) by
    field_simp; ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_one, norm_div, norm_one]
  gcongr

-- Lemme 1's kernel `K(z)` for `(s - 1/2)^{-3}`.
private noncomputable def K (σ z : ℝ) : ℂ := mellinInv σ (fun s => ((s - 1 / 2) ^ 3)⁻¹) z

private theorem K_of_le_one {σ z : ℝ} (hσ : 1 / 2 < σ) (hz : 0 < z) (hz1 : z ≤ 1) :
    K σ z = ((z ^ (-(1 / 2 : ℝ)) * Real.log z ^ 2 / 2 : ℝ) : ℂ) := by
  rw [K]
  convert mellinInv_inv_sub_pow_of_le_one (m := 3) (a := 1 / 2) (by norm_num) hσ hz hz1 using 1
  · congr 1; funext s; push_cast; ring
  · norm_num [sq_abs]

private theorem K_of_one_le {σ z : ℝ} (hσ : 1 / 2 < σ) (hz1 : 1 ≤ z) : K σ z = 0 := by
  rw [K]
  convert mellinInv_inv_sub_pow_of_one_le (m := 3) (a := 1 / 2) (by norm_num) hσ hz1 using 1
  congr 1; funext s; push_cast; ring

-- On `u > 0`, `A(u) = x √(u/x) ((log (u/x))² - 4 log (u/x) + 8)` is an antiderivative of
-- `(u/x)^{-1/2} (log (u/x))²/2`; for `σ > 1/2` this equals `K(u/x)` only for `0 < u ≤ x`
-- (`K = 0` beyond `x`), which is the range where it is used.
private theorem hasDerivAt_A {x u : ℝ} (hx : 0 < x) (hu : 0 < u) :
    HasDerivAt (fun u => x * √(x⁻¹ * u) * (Real.log (x⁻¹ * u) ^ 2 - 4 * Real.log (x⁻¹ * u) + 8))
      ((x⁻¹ * u) ^ (-(1 / 2 : ℝ)) * Real.log (x⁻¹ * u) ^ 2 / 2) u := by
  have hv : 0 < x⁻¹ * u := by positivity
  have h1 : HasDerivAt (fun u => x⁻¹ * u) x⁻¹ u := by
    simpa using (hasDerivAt_id u).const_mul x⁻¹
  have hs := (Real.hasDerivAt_sqrt hv.ne').comp u h1
  have hl := (Real.hasDerivAt_log hv.ne').comp u h1
  have h := ((hs.const_mul x).mul (((hl.pow 2).sub (hl.const_mul 4)).add_const 8))
  convert h using 1
  · funext v
    simp only [Function.comp_apply, Pi.mul_apply, Pi.sub_apply, Pi.pow_apply]
  · simp only [Function.comp_apply, Pi.sub_apply, Pi.pow_apply]
    have hsq : 0 < √(x⁻¹ * u) := Real.sqrt_pos.2 hv
    rw [Real.rpow_neg hv.le, ← Real.sqrt_eq_rpow]
    have hss : √(x⁻¹ * u) * √(x⁻¹ * u) = x⁻¹ * u := Real.mul_self_sqrt hv.le
    set l := Real.log (x⁻¹ * u)
    set w := √(x⁻¹ * u)
    rw [show (x⁻¹ * u)⁻¹ = (w * w)⁻¹ by rw [hss]]
    norm_num
    field_simp
    ring

-- `∫_{(1, ∞)} K(u/x) du = 8x - √x (L² + 4L + 8)` for `x > 1`.
private theorem integral_K {σ x : ℝ} (hσ : 1 / 2 < σ) (hx : 1 < x) :
    ∫ u in Ioi 1, K σ (x⁻¹ * u) =
      ((8 * x - √x * (Real.log x ^ 2 + 4 * Real.log x + 8) : ℝ) : ℂ) := by
  have hx0 : 0 < x := one_pos.trans hx
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
    (fun u hu => K_of_one_le hσ (by
      have : x < u := not_le.1 fun h => hu.2 ⟨hu.1, h⟩
      rw [le_inv_mul_iff₀ hx0]; linarith)),
    ← intervalIntegral.integral_of_le hx.le]
  have hcongr : ∫ u in (1 : ℝ)..x, K σ (x⁻¹ * u) =
      ∫ u in (1 : ℝ)..x, (((x⁻¹ * u) ^ (-(1 / 2 : ℝ)) * Real.log (x⁻¹ * u) ^ 2 / 2 : ℝ) : ℂ) := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le hx.le] at hu
    exact K_of_le_one hσ (by have := hu.1; positivity)
      (by rw [inv_mul_le_iff₀ hx0]; linarith [hu.2])
  rw [hcongr, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u hu => hasDerivAt_A hx0 (by
      rw [uIcc_of_le hx.le] at hu; linarith [hu.1]))]
  · congr 1
    simp only [inv_mul_cancel₀ hx0.ne', Real.sqrt_one, Real.log_one, mul_one, Real.log_inv,
      Real.sqrt_inv]
    have hs : 0 < √x := Real.sqrt_pos.2 hx0
    have hss : √x * √x = x := Real.mul_self_sqrt hx0.le
    have hxs : x * (√x)⁻¹ = √x := by
      rw [mul_inv_eq_iff_eq_mul₀ hs.ne']; exact hss.symm
    rw [hxs]
    ring
  · refine ContinuousOn.intervalIntegrable fun u hu => ?_
    rw [uIcc_of_le hx.le] at hu
    have hv : 0 < x⁻¹ * u := by have := hu.1; positivity
    have hc1 : ContinuousAt (fun u => (x⁻¹ * u) ^ (-(1 / 2 : ℝ))) u :=
      (continuousAt_const.mul continuousAt_id).rpow_const (Or.inl hv.ne')
    have hc2 : ContinuousAt (fun u => Real.log (x⁻¹ * u)) u :=
      (Real.continuousAt_log hv.ne').comp (continuousAt_const.mul continuousAt_id)
    exact ((hc1.mul (hc2.pow 2)).div_const 2).continuousWithinAt

end OesterleResidueBoundEight

open OesterleResidueBoundEight

/-- **Oesterlé's residue bound (3.4.8).** Let `σ > 1` and `x > 0`, and put `L = log x`. Then
$$\int_{\sigma-i\infty}^{\sigma+i\infty} x^s\,\frac{s}{s - 1}\,(s - \tfrac12)^{-3}\,
  \frac{ds}{2\pi i}$$
is real, equal to `8x - x^{1/2} (L + 4)²/2` for `x ≥ 1` and to `0` for `x ≤ 1`, and at most `8x`.

Here the integral is Mathlib's `mellinInv σ (fun s => s / (s - 1) * ((s - 1/2) ^ 3)⁻¹) x⁻¹`
(Mathlib's inverse Mellin transform is taken against `x^{-s}`), and `≤` is the order of
`ComplexOrder`.

Source: recomputed; Oesterlé states (3.4.8), J. Oesterlé, *Nombres de classes des corps
quadratiques imaginaires*, Séminaire Bourbaki exposé 631, Astérisque 121–122 (1985), 309–323,
§3.4, (3.4.8) (p. 317). -/
theorem mellinInv_div_sub_one_mul_inv_sub_half_pow_three {σ : ℝ} (hσ : 1 < σ) {x : ℝ}
    (hx : 0 < x) :
    mellinInv σ (fun s => s / (s - 1) * ((s - 1 / 2) ^ 3)⁻¹) x⁻¹ =
        ((if 1 ≤ x then 8 * x - √x * (Real.log x + 4) ^ 2 / 2 else 0 : ℝ) : ℂ) ∧
      mellinInv σ (fun s => s / (s - 1) * ((s - 1 / 2) ^ 3)⁻¹) x⁻¹ ≤ ((8 * x : ℝ) : ℂ) := by
  have hσ' : 1 / 2 < σ := by linarith
  have hy : 0 < x⁻¹ := inv_pos.2 hx
  set ν : Fin 1 → Measure ℝ := fun _ => nu with hν
  have hG : Integrable fun y : ℝ => ((((σ : ℂ) + y * I) - 1 / 2) ^ 3)⁻¹ := by
    simpa using (MellinInversePowerOfLinear.integrable_inv_sub_pow_vertical
      (m := 3) (a := 1 / 2) (σ := σ) (by norm_num) hσ')
  obtain ⟨-, hint, hformula⟩ := mellinInv_prod_transform_mul (fun s => ((s - 1 / 2) ^ 3)⁻¹)
    hG ν (fun _ => integrableOn_nu hσ) hy
  -- The left side is the inverse Mellin transform of `ν̂(s) (s - 1/2)^{-3}`.
  have hline : mellinInv σ (fun s => s / (s - 1) * ((s - 1 / 2) ^ 3)⁻¹) x⁻¹ =
      mellinInv σ (fun s => (∏ j, ∫ t in Ioi 0, (t : ℂ) ^ (-s) ∂ν j) * ((s - 1 / 2) ^ 3)⁻¹)
        x⁻¹ := by
    simp only [mellinInv]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [hν, Fin.prod_univ_one]
    rw [transform_nu (by simpa using hσ)]
  -- From `Fin 1 → ℝ` to `ℝ`.
  set e := MeasurableEquiv.funUnique (Fin 1) ℝ
  have hmp : MeasurePreserving e (Measure.pi fun j => (ν j).restrict (Ioi 0))
      (nu.restrict (Ioi 0)) := by convert measurePreserving_funUnique (nu.restrict (Ioi 0)) (Fin 1)
  have hfun : (fun t : Fin 1 → ℝ => K σ (x⁻¹ * ∏ j, t j)) = (fun u => K σ (x⁻¹ * u)) ∘ e := by
    funext t; simp [e, K]
  have hint1 : Integrable (fun u => K σ (x⁻¹ * u)) (nu.restrict (Ioi 0)) := by
    rw [← hmp.integrable_comp_emb e.measurableEmbedding, ← hfun]
    exact hint
  rw [nu_restrict] at hint1
  have hval : mellinInv σ (fun s => s / (s - 1) * ((s - 1 / 2) ^ 3)⁻¹) x⁻¹ =
      K σ x⁻¹ + ∫ u in Ioi 1, K σ (x⁻¹ * u) := by
    rw [hline, hformula]
    change ∫ t : Fin 1 → ℝ, K σ (x⁻¹ * ∏ j, t j) ∂_ = _
    rw [hfun]
    change ∫ t, (fun u => K σ (x⁻¹ * u)) (e t) ∂_ = _
    rw [hmp.integral_comp' (g := fun u => K σ (x⁻¹ * u)), nu_restrict,
      integral_add_measure (integrable_add_measure.1 hint1).1 (integrable_add_measure.1 hint1).2,
      integral_dirac, mul_one]
  have hres : mellinInv σ (fun s => s / (s - 1) * ((s - 1 / 2) ^ 3)⁻¹) x⁻¹ =
      ((if 1 ≤ x then 8 * x - √x * (Real.log x + 4) ^ 2 / 2 else 0 : ℝ) : ℂ) := by
    rw [hval]
    rcases lt_or_ge 1 x with hx1 | hx1
    · simp only [hx1.le, ↓reduceIte]
      rw [K_of_le_one hσ' hy (inv_le_one_of_one_le₀ hx1.le), integral_K hσ' hx1,
        ← ofReal_add]
      congr 1
      rw [Real.rpow_neg hy.le, Real.inv_rpow hx.le, inv_inv, ← Real.sqrt_eq_rpow, Real.log_inv]
      ring
    · rw [K_of_one_le hσ' (one_le_inv₀ hx |>.2 hx1), zero_add]
      rw [setIntegral_congr_fun measurableSet_Ioi (g := fun _ => (0 : ℂ)) fun u hu =>
        K_of_one_le hσ' (one_le_mul_of_one_le_of_one_le (one_le_inv₀ hx |>.2 hx1)
          (le_of_lt (mem_Ioi.1 hu)))]
      rw [integral_zero]
      by_cases h : 1 ≤ x
      · have hx1' : x = 1 := le_antisymm hx1 h
        simp only [h, ↓reduceIte]
        rw [hx1', Real.sqrt_one, Real.log_one]
        norm_num
      · simp only [h, ↓reduceIte, ofReal_zero]
  refine ⟨hres, ?_⟩
  rw [hres, Complex.real_le_real]
  split_ifs
  · nlinarith [sq_nonneg (Real.log x + 4), Real.sqrt_nonneg x]
  · linarith

/-- **Oesterlé's residue bound (3.4.8).** Let `σ > 1`. Then for every `x > 0` the integral below is
real, and
$$\int_{\sigma-i\infty}^{\sigma+i\infty} x^s\,\frac{s}{s - 1}\,(s - \tfrac12)^{-3}\,
  \frac{ds}{2\pi i} \le 8x.$$

Here the integral is Mathlib's `mellinInv σ (fun s => s / (s - 1) * ((s - 1/2) ^ 3)⁻¹) x⁻¹`, and
`≤` is the order of `ComplexOrder`, under which a number at most a real number is real. This is the
bound of `mellinInv_div_sub_one_mul_inv_sub_half_pow_three` without its value.

Source: J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki
exposé 631, Astérisque 121–122 (1985), 309–323, §3.4, (3.4.8) (p. 317). -/
theorem mellinInv_div_sub_one_mul_inv_sub_half_pow_three_le {σ : ℝ} (hσ : 1 < σ) {x : ℝ}
    (hx : 0 < x) :
    mellinInv σ (fun s => s / (s - 1) * ((s - 1 / 2) ^ 3)⁻¹) x⁻¹ ≤ ((8 * x : ℝ) : ℂ) :=
  (mellinInv_div_sub_one_mul_inv_sub_half_pow_three hσ hx).2

end MetaMathlibExt
