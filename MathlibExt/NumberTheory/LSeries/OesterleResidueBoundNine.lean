/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LSeries.OesterleResidueBoundEight
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Oesterlé's residue bound (3.4.9)

For `σ > 1` and `x > 0`, with `L = log x`,
`∫_σ x^s (s/(s - 1))² (s - 1/2)^{-3} ds/(2πi)` is `x (8L - 32) + x^{1/2} (L + 8)²/2` for `x ≥ 1`
and `0` for `x ≤ 1`; it is at most `4 x^{1+ε}/ε` for every `ε > 0`.

## Proof

The integrand is `x^s ν̂(s)` times the kernel of (3.4.8), so by
`MetaMathlibExt.mellinInv_prod_transform_mul` the integral is `H(1/x) + ∫_1^∞ H(u/x) du`, with `H`
the value of (3.4.8) (`MetaMathlibExt.mellinInv_div_sub_one_mul_inv_sub_half_pow_three`); the
antiderivative `u ↦ 8x log u - √(xu) (ℓ² + 12ℓ + 40)`, `ℓ = log (x/u)`, evaluates it. The bound uses
`(L + 8)² ≤ 64 e^{L/2}` and `2t ≤ e^t`, both from `1 + t + t²/2 ≤ e^t`.
-/

@[expose] public section

namespace MetaMathlibExt

open Complex MeasureTheory Set OesterleResidueBoundEight
open scoped ComplexOrder

namespace OesterleResidueBoundNine

-- The (3.4.8) kernel `H(z)` and its value.
private noncomputable def H (σ z : ℝ) : ℂ :=
  mellinInv σ (fun s => s / (s - 1) * ((s - 1 / 2) ^ 3)⁻¹) z

private theorem H_eq {σ : ℝ} (hσ : 1 < σ) {z : ℝ} (hz : 0 < z) :
    H σ z = ((if 1 ≤ z⁻¹ then 8 * z⁻¹ - √z⁻¹ * (Real.log z⁻¹ + 4) ^ 2 / 2 else 0 : ℝ) : ℂ) := by
  have h := (mellinInv_div_sub_one_mul_inv_sub_half_pow_three hσ (inv_pos.2 hz)).1
  rw [inv_inv] at h
  exact h

-- On `u > 0`, `B(u) = 8x log u - √(xu) (ℓ² + 12ℓ + 40)`, `ℓ = log (x/u)`, is an antiderivative of
-- `8x/u - √(x/u) (ℓ + 4)²/2`; this equals `H(u/x)` only for `0 < u ≤ x` (`H = 0` beyond `x`),
-- which is the range where it is used.
private theorem hasDerivAt_B {x u : ℝ} (hx : 0 < x) (hu : 0 < u) :
    HasDerivAt (fun u => 8 * x * Real.log u -
        √(x * u) * (Real.log (x / u) ^ 2 + 12 * Real.log (x / u) + 40))
      (8 * x / u - √(x / u) * (Real.log (x / u) + 4) ^ 2 / 2) u := by
  have hxu : 0 < x * u := mul_pos hx hu
  have hq : 0 < x / u := div_pos hx hu
  have h1 : HasDerivAt (fun u => x * u) x u := by simpa using (hasDerivAt_id u).const_mul x
  have h2 : HasDerivAt (fun u => x / u) (-(x / u ^ 2)) u := by
    simpa [div_eq_mul_inv] using (hasDerivAt_inv hu.ne').const_mul x
  have hs := (Real.hasDerivAt_sqrt hxu.ne').comp u h1
  have hl := (Real.hasDerivAt_log hq.ne').comp u h2
  have hlu := Real.hasDerivAt_log hu.ne'
  have h := ((hlu.const_mul (8 * x)).sub
    (hs.mul (((hl.pow 2).add (hl.const_mul 12)).add_const 40)))
  convert h using 1
  · funext v
    simp only [Function.comp_apply, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
  · simp only [Function.comp_apply, Pi.add_apply, Pi.pow_apply]
    have hsxu : 0 < √(x * u) := Real.sqrt_pos.2 hxu
    have hsq : √(x / u) = √(x * u) / u := by
      rw [show x / u = (x * u) / u ^ 2 by field_simp, Real.sqrt_div' _ (by positivity),
        Real.sqrt_sq hu.le]
    have hss : √(x * u) * √(x * u) = x * u := Real.mul_self_sqrt hxu.le
    rw [hsq]
    set l := Real.log (x / u)
    set w := √(x * u)
    have hx' : x = w * w / u := by rw [hss]; field_simp
    rw [hx']
    norm_num
    field_simp
    ring

-- `∫_{(1, ∞)} H(u/x) du` for `x > 1`.
private theorem integral_H {σ x : ℝ} (hσ : 1 < σ) (hx : 1 < x) :
    ∫ u in Ioi 1, H σ (x⁻¹ * u) =
      ((8 * x * Real.log x - 40 * x + √x * (Real.log x ^ 2 + 12 * Real.log x + 40) : ℝ) : ℂ) := by
  have hx0 : 0 < x := one_pos.trans hx
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
    (fun u hu => by
      have hxu : x < u := not_le.1 fun h => hu.2 ⟨hu.1, h⟩
      have hu0 : 0 < u := hx0.trans hxu
      have hlt : ¬(1 ≤ (x⁻¹ * u)⁻¹) := by
        rw [mul_inv, inv_inv, ← div_eq_mul_inv, not_le, div_lt_one hu0]; exact hxu
      rw [H_eq hσ (by positivity)]
      simp only [hlt, ↓reduceIte, ofReal_zero]),
    ← intervalIntegral.integral_of_le hx.le]
  have hcongr : ∫ u in (1 : ℝ)..x, H σ (x⁻¹ * u) =
      ∫ u in (1 : ℝ)..x, ((8 * x / u - √(x / u) * (Real.log (x / u) + 4) ^ 2 / 2 : ℝ) : ℂ) := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le hx.le] at hu
    have hu0 : 0 < u := one_pos.trans_le hu.1
    have hle : 1 ≤ (x⁻¹ * u)⁻¹ := by
      rw [mul_inv, inv_inv, ← div_eq_mul_inv, one_le_div hu0]; exact hu.2
    rw [H_eq hσ (by positivity)]
    simp only [hle, ↓reduceIte]
    congr 1
    rw [mul_inv, inv_inv, ← div_eq_mul_inv]
    ring
  rw [hcongr, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u hu => hasDerivAt_B hx0 (by
      rw [uIcc_of_le hx.le] at hu; linarith [hu.1]))]
  · congr 1
    simp only [Real.log_one, mul_one, div_one, div_self hx0.ne', mul_zero]
    have hss : √(x * x) = x := Real.sqrt_mul_self hx0.le
    rw [hss]
    ring
  · refine ContinuousOn.intervalIntegrable fun u hu => ?_
    rw [uIcc_of_le hx.le] at hu
    have hu0 : 0 < u := one_pos.trans_le hu.1
    have hq : 0 < x / u := div_pos hx0 hu0
    refine ContinuousAt.continuousWithinAt ?_
    have hc1 : ContinuousAt (fun u => x / u) u := continuousAt_const.div continuousAt_id hu0.ne'
    exact ((continuousAt_const.div continuousAt_id hu0.ne').sub
      ((Real.continuous_sqrt.continuousAt.comp hc1).mul
        (((Real.continuousAt_log hq.ne').comp hc1).add continuousAt_const |>.pow 2) |>.div_const 2))

-- `(L + 8)² ≤ 64 e^{L/2}` for `L ≥ 0`.
private theorem sq_add_eight_le {L : ℝ} (hL : 0 ≤ L) : (L + 8) ^ 2 ≤ 64 * Real.exp (L / 2) := by
  have h := Real.quadratic_le_exp_of_nonneg (show 0 ≤ L / 2 by linarith)
  nlinarith [sq_nonneg L]

-- `2t ≤ e^t` for `t ≥ 0`.
private theorem two_mul_le_exp {t : ℝ} (ht : 0 ≤ t) : 2 * t ≤ Real.exp t := by
  have h := Real.quadratic_le_exp_of_nonneg ht
  nlinarith [sq_nonneg (t - 1)]

end OesterleResidueBoundNine

open OesterleResidueBoundNine

/-- **Oesterlé's residue bound (3.4.9).** Let `σ > 1` and `x > 0`, and put `L = log x`. Then
$$\int_{\sigma-i\infty}^{\sigma+i\infty} x^s\,\Bigl(\frac{s}{s - 1}\Bigr)^2(s - \tfrac12)^{-3}\,
  \frac{ds}{2\pi i}$$
is real, equal to `x (8L - 32) + x^{1/2} (L + 8)²/2` for `x ≥ 1` and to `0` for `x ≤ 1`, and for
every `ε > 0` it is at most `4 x^{1+ε}/ε`.

Here the integral is Mathlib's
`mellinInv σ (fun s => (s / (s - 1)) ^ 2 * ((s - 1/2) ^ 3)⁻¹) x⁻¹` (Mathlib's inverse Mellin
transform is taken against `x^{-s}`), and `≤` is the order of `ComplexOrder`.

Source: recomputed; Oesterlé states (3.4.9), J. Oesterlé, *Nombres de classes des corps
quadratiques imaginaires*, Séminaire Bourbaki exposé 631, Astérisque 121–122 (1985), 309–323,
§3.4, (3.4.9) (p. 317). -/
theorem mellinInv_div_sub_one_sq_mul_inv_sub_half_pow_three {σ : ℝ} (hσ : 1 < σ) {x : ℝ}
    (hx : 0 < x) :
    mellinInv σ (fun s => (s / (s - 1)) ^ 2 * ((s - 1 / 2) ^ 3)⁻¹) x⁻¹ =
        ((if 1 ≤ x then x * (8 * Real.log x - 32) + √x * (Real.log x + 8) ^ 2 / 2 else 0 : ℝ) :
          ℂ) ∧
      ∀ ε : ℝ, 0 < ε → mellinInv σ (fun s => (s / (s - 1)) ^ 2 * ((s - 1 / 2) ^ 3)⁻¹) x⁻¹ ≤
        ((4 * x ^ (1 + ε) / ε : ℝ) : ℂ) := by
  have hy : 0 < x⁻¹ := inv_pos.2 hx
  set ν : Fin 1 → Measure ℝ := fun _ => nu with hν
  obtain ⟨-, hint, hformula⟩ := mellinInv_prod_transform_mul
    (fun s => s / (s - 1) * ((s - 1 / 2) ^ 3)⁻¹)
    (integrable_div_sub_one_mul_inv_sub_half_pow_three hσ) ν (fun _ => integrableOn_nu hσ) hy
  have hline : mellinInv σ (fun s => (s / (s - 1)) ^ 2 * ((s - 1 / 2) ^ 3)⁻¹) x⁻¹ =
      mellinInv σ (fun s => (∏ j, ∫ t in Ioi 0, (t : ℂ) ^ (-s) ∂ν j) *
        (s / (s - 1) * ((s - 1 / 2) ^ 3)⁻¹)) x⁻¹ := by
    simp only [mellinInv]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [hν, Fin.prod_univ_one]
    rw [transform_nu (by simpa using hσ)]
    ring
  set e := MeasurableEquiv.funUnique (Fin 1) ℝ
  have hmp : MeasurePreserving e (Measure.pi fun j => (ν j).restrict (Ioi 0))
      (nu.restrict (Ioi 0)) := by convert measurePreserving_funUnique (nu.restrict (Ioi 0)) (Fin 1)
  have hfun : (fun t : Fin 1 → ℝ => H σ (x⁻¹ * ∏ j, t j)) = (fun u => H σ (x⁻¹ * u)) ∘ e := by
    funext t; simp [e, H]
  have hint1 : Integrable (fun u => H σ (x⁻¹ * u)) (nu.restrict (Ioi 0)) := by
    rw [← hmp.integrable_comp_emb e.measurableEmbedding, ← hfun]
    exact hint
  rw [nu_restrict] at hint1
  have hval : mellinInv σ (fun s => (s / (s - 1)) ^ 2 * ((s - 1 / 2) ^ 3)⁻¹) x⁻¹ =
      H σ x⁻¹ + ∫ u in Ioi 1, H σ (x⁻¹ * u) := by
    rw [hline, hformula]
    change ∫ t : Fin 1 → ℝ, H σ (x⁻¹ * ∏ j, t j) ∂_ = _
    rw [hfun]
    change ∫ t, (fun u => H σ (x⁻¹ * u)) (e t) ∂_ = _
    rw [hmp.integral_comp' (g := fun u => H σ (x⁻¹ * u)), nu_restrict,
      integral_add_measure (integrable_add_measure.1 hint1).1 (integrable_add_measure.1 hint1).2,
      integral_dirac, mul_one]
  have hres : mellinInv σ (fun s => (s / (s - 1)) ^ 2 * ((s - 1 / 2) ^ 3)⁻¹) x⁻¹ =
      ((if 1 ≤ x then x * (8 * Real.log x - 32) + √x * (Real.log x + 8) ^ 2 / 2 else 0 : ℝ) :
        ℂ) := by
    rw [hval]
    rcases lt_or_ge 1 x with hx1 | hx1
    · simp only [hx1.le, ↓reduceIte]
      rw [H_eq hσ hy, inv_inv]
      simp only [hx1.le, ↓reduceIte]
      rw [integral_H hσ hx1, ← ofReal_add]
      congr 1
      ring
    · rw [H_eq hσ hy, inv_inv]
      rw [setIntegral_congr_fun measurableSet_Ioi (g := fun _ => (0 : ℂ)) fun u hu => by
        have hu0 : 0 < u := one_pos.trans (mem_Ioi.1 hu)
        have hlt : ¬(1 ≤ (x⁻¹ * u)⁻¹) := by
          rw [mul_inv, inv_inv, ← div_eq_mul_inv, not_le, div_lt_one hu0]
          exact hx1.trans_lt (mem_Ioi.1 hu)
        rw [H_eq hσ (mul_pos hy hu0)]
        simp only [hlt, ↓reduceIte, ofReal_zero]]
      rw [integral_zero, add_zero]
      by_cases h : 1 ≤ x
      · have hx1' : x = 1 := le_antisymm hx1 h
        simp only [hx1', le_refl, ↓reduceIte, Real.sqrt_one, Real.log_one]
        norm_num
      · simp only [h, ↓reduceIte]
  refine ⟨hres, fun ε hε => ?_⟩
  rw [hres, Complex.real_le_real]
  have hpow : x ^ (1 + ε) = x * Real.exp (ε * Real.log x) := by
    rw [Real.rpow_add hx, Real.rpow_one, Real.rpow_def_of_pos hx, mul_comm (Real.log x)]
  split_ifs with h1
  · have hL : 0 ≤ Real.log x := Real.log_nonneg h1
    have hsx : √x = Real.exp (Real.log x / 2) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx]; ring_nf
    have h8 := sq_add_eight_le hL
    have h2 := two_mul_le_exp (show 0 ≤ ε * Real.log x by positivity)
    have hex : 0 < Real.exp (Real.log x / 2) := Real.exp_pos _
    have hxe : Real.exp (Real.log x / 2) * Real.exp (Real.log x / 2) = x := by
      rw [← Real.exp_add, show Real.log x / 2 + Real.log x / 2 = Real.log x by ring,
        Real.exp_log hx]
    rw [hpow, hsx]
    rw [le_div_iff₀ hε]
    nlinarith [mul_le_mul_of_nonneg_left h8 hex.le, mul_le_mul_of_nonneg_left h2 hx.le]
  · positivity

/-- **Oesterlé's residue bound (3.4.9).** Let `σ > 1`. Then for every `x > 0` the integral below is
real, and for every `ε > 0`
$$\int_{\sigma-i\infty}^{\sigma+i\infty} x^s\,\Bigl(\frac{s}{s - 1}\Bigr)^2(s - \tfrac12)^{-3}\,
  \frac{ds}{2\pi i} \le \frac{4 x^{1+\varepsilon}}{\varepsilon}.$$

Here the integral is Mathlib's
`mellinInv σ (fun s => (s / (s - 1)) ^ 2 * ((s - 1/2) ^ 3)⁻¹) x⁻¹`, and `≤` is the order of
`ComplexOrder`, under which a number at most a real number is real. This is the bound of
`mellinInv_div_sub_one_sq_mul_inv_sub_half_pow_three` without its value.

Source: J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki
exposé 631, Astérisque 121–122 (1985), 309–323, §3.4, (3.4.9) (p. 317). -/
theorem mellinInv_div_sub_one_sq_mul_inv_sub_half_pow_three_le {σ : ℝ} (hσ : 1 < σ) {x : ℝ}
    (hx : 0 < x) {ε : ℝ} (hε : 0 < ε) :
    mellinInv σ (fun s => (s / (s - 1)) ^ 2 * ((s - 1 / 2) ^ 3)⁻¹) x⁻¹ ≤
        ((4 * x ^ (1 + ε) / ε : ℝ) : ℂ) :=
  (mellinInv_div_sub_one_sq_mul_inv_sub_half_pow_three hσ hx).2 ε hε

end MetaMathlibExt
