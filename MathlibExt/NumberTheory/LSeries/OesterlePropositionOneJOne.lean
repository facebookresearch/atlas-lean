/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LSeries.OesterleResidueBoundSeven
public import MathlibExt.Analysis.MellinInverseKernelTimesTransforms
public import MathlibExt.NumberTheory.LSeries.OesterleDominatingSeriesBound
public import MathlibExt.Analysis.SpecialFunctions.Gamma.IteratedDerivOne
public import MathlibExt.NumberTheory.Harmonic.EulerMascheroniDecimal
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.Harmonic.GammaDeriv

/-!
# Oesterlé's Proposition 1 a): the bound for `J₁`

For `d, M, U > 0`, `σ > 1/2` and `h ≥ 0`,
`J₁ = h² ∫_σ d^{s-1/2} γ(s + 1/2) U^{-s} s² (s - 1/2)^{-5} ds/(2πi)`, with `γ(s) = M^s Γ(s)²`, is at
most `c₄ (h²/√U) (|log(dM/U)| + 3)⁴` with `c₄ = M/72` (Oesterlé prints `M/96`).

## Proof

`d^{s-1/2} M^{s+1/2} U^{-s} = d^{-1/2} M^{1/2} y^{-s}` with `y = U/(dM)`, and `Γ(s + 1/2)²` is the
product of the transforms of the Γ measure (twice). By `MetaMathlibExt.mellinInv_prod_transform_mul`
with the kernel `s² (s - 1/2)^{-5}`, the integral is `d^{-1/2} M^{1/2} ∫ H(y t₁ t₂)`, where
`H(z) ≤ z^{-1/2} B(log(1/z))`, `B(L) = L²(L + 8)²/96`, by (3.4.7)
(`MetaMathlibExt.mellinInv_sq_mul_inv_sub_half_pow_five`). With `Y = log(dM/U)` and
`u_j = -log t_j`, `B(Y + u₁ + u₂)` is a polynomial in `u₁, u₂`, and `∫ t^{-1/2} (-log t)^a dμ_Γ` is
the moment `m_a = ∫_0^∞ (log u)^a e^{-u} du` (substitute `t = 1/u`), known for `a ≤ 4`
(`Complex.integral_log_pow_mul_exp_neg_two_three_four`). So the integral is at most
`(M/√U) P(Y)/96` with `P` monic of degree 4; the bounds `0.5772 < γ < 0.5773`,
`1.2020 < ζ(3) < 1.2021` and Mathlib's bounds on `π` show that its odd coefficients are
nonnegative and that `P(|Y|) ≤ (4/3)(|Y| + 3)⁴` coefficientwise.
-/

@[expose] public section

namespace MetaMathlibExt

open Complex MeasureTheory Set OesterleDominatingSeriesBound
open scoped ComplexOrder

namespace OesterlePropositionOneJOne

-- `x^z = exp(log x · z)` for `x > 0`.
private theorem cpow_pos {x : ℝ} (hx : 0 < x) (z : ℂ) :
    (x : ℂ) ^ z = exp ((Real.log x : ℂ) * z) := by
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.2 hx.ne'), ofReal_log hx.le]

-- `d^{s-1/2} M^{s+1/2} U^{-s} = d^{-1/2} M^{1/2} (U/(dM))^{-s}`.
private theorem kernel_split {d M U : ℝ} (hd : 0 < d) (hM : 0 < M) (hU : 0 < U) (s : ℂ) :
    (d : ℂ) ^ (s - 1 / 2) * (M : ℂ) ^ (s + 1 / 2) * (U : ℂ) ^ (-s) =
      ((d ^ (-(1 / 2 : ℝ)) * M ^ (1 / 2 : ℝ) : ℝ) : ℂ) * ((U / (d * M) : ℝ) : ℂ) ^ (-s) := by
  have hy : 0 < U / (d * M) := by positivity
  have hc : 0 < d ^ (-(1 / 2 : ℝ)) * M ^ (1 / 2 : ℝ) := by positivity
  rw [cpow_pos hd, cpow_pos hM, cpow_pos hU, cpow_pos hy, ← exp_add, ← exp_add,
    show ((d ^ (-(1 / 2 : ℝ)) * M ^ (1 / 2 : ℝ) : ℝ) : ℂ) =
      exp ((Real.log (d ^ (-(1 / 2 : ℝ)) * M ^ (1 / 2 : ℝ)) : ℂ)) by
    rw [← ofReal_exp, Real.exp_log hc], ← exp_add]
  congr 1
  rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hd, Real.log_rpow hM,
    Real.log_div hU.ne' (by positivity), Real.log_mul hd.ne' hM.ne']
  push_cast
  ring

-- The Γ measure's density.
private theorem gammaMeasure_def : gammaMeasure =
    volume.withDensity fun t => ENNReal.ofReal (Real.exp (-t⁻¹) * t⁻¹ ^ (3 / 2 : ℝ)) := rfl

private theorem measurable_rho :
    Measurable fun t : ℝ => Real.exp (-t⁻¹) * t⁻¹ ^ (3 / 2 : ℝ) := by fun_prop

-- `x^{-2} g(1/x) = ρ(x) x^{-1/2} (-log x)^a` for `g(u) = (log u)^a e^{-u}`.
private theorem density_eq (a : ℕ) {x : ℝ} (hx : 0 < x) :
    (|(-1 : ℝ)| * x ^ ((-1 : ℝ) - 1)) • (Real.log (x ^ (-1 : ℝ)) ^ a * Real.exp (-x ^ (-1 : ℝ))) =
      (Real.exp (-x⁻¹) * x⁻¹ ^ (3 / 2 : ℝ)) * (x ^ (-(1 / 2 : ℝ)) * (-Real.log x) ^ a) := by
  rw [Real.rpow_neg_one, Real.log_inv, smul_eq_mul, abs_neg, abs_one, one_mul,
    Real.inv_rpow hx.le, ← Real.rpow_neg hx.le]
  have h2 : x ^ ((-1 : ℝ) - 1) = x ^ (-(3 / 2 : ℝ)) * x ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_add hx]; norm_num
  rw [h2]
  ring

-- The moments of the Γ measure: `∫ t^{-1/2} (-log t)^a dμ_Γ = ∫_0^∞ (log u)^a e^{-u} du`.
private theorem moment (a : ℕ) :
    IntegrableOn (fun t : ℝ => t ^ (-(1 / 2 : ℝ)) * (-Real.log t) ^ a) (Ioi 0) gammaMeasure ∧
      ∫ t in Ioi 0, t ^ (-(1 / 2 : ℝ)) * (-Real.log t) ^ a ∂gammaMeasure =
        ∫ u in Ioi 0, Real.log u ^ a * Real.exp (-u) := by
  have hg := Complex.integrableOn_log_pow_mul_exp_neg a
  have hsub := (integrableOn_Ioi_comp_rpow_iff
    (fun u : ℝ => Real.log u ^ a * Real.exp (-u)) (p := -1) (by norm_num)).2 hg
  refine ⟨?_, ?_⟩
  · rw [IntegrableOn, gammaMeasure_def, restrict_withDensity measurableSet_Ioi,
      integrable_withDensity_iff measurable_rho.ennreal_ofReal
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine IntegrableOn.congr_fun hsub (fun x hx => ?_) measurableSet_Ioi
    have hx' : (0 : ℝ) < x := hx
    rw [density_eq a hx', ENNReal.toReal_ofReal (by positivity)]
    ring
  · rw [gammaMeasure_def, setIntegral_withDensity_eq_setIntegral_toReal_smul
      measurable_rho.ennreal_ofReal (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _
      measurableSet_Ioi, ← integral_comp_rpow_Ioi (fun u : ℝ => Real.log u ^ a * Real.exp (-u))
        (show (-1 : ℝ) ≠ 0 by norm_num)]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hx' : (0 : ℝ) < x := hx
    rw [density_eq a hx', ENNReal.toReal_ofReal (by positivity), smul_eq_mul]

-- The polynomial `P(Y) = Y⁴ + c₃Y³ + c₂Y² + c₁Y + c₀` of the moments is at most
-- `(4/3)(|Y| + 3)⁴`, for `g = γ`, `s = ζ(2)`, `z = ζ(3)` in their decimal ranges.
private theorem poly_le {g s z : ℝ} (hg0 : 0.5772 < g) (hg1 : g < 0.5773) (hs0 : 1.6449333 < s)
    (hs1 : s < 1.6449345) (hz0 : 1.2020 < z) (hz1 : z < 1.2021) (Y : ℝ) :
    Y ^ 4 + (16 - 8 * g) * Y ^ 3 + (24 * g ^ 2 + 12 * s - 96 * g + 64) * Y ^ 2 +
      (-32 * g ^ 3 - 48 * g * s - 16 * z + 192 * g ^ 2 + 96 * s - 256 * g) * Y +
      (16 * g ^ 4 + 48 * g ^ 2 * s + 32 * g * z + 84 / 5 * s ^ 2 - 128 * g ^ 3 - 192 * g * s -
        64 * z + 256 * g ^ 2 + 128 * s) ≤ 4 / 3 * (|Y| + 3) ^ 4 := by
  have hg : 0 ≤ g := by linarith
  have hs : 0 ≤ s := by linarith
  -- Monomial bounds.
  have a1 : g ^ 4 ≤ 0.5773 ^ 4 := pow_le_pow_left₀ hg hg1.le 4
  have a2 : g ^ 2 * s ≤ 0.5773 ^ 2 * 1.6449345 :=
    mul_le_mul (pow_le_pow_left₀ hg hg1.le 2) hs1.le hs (by positivity)
  have a3 : g * z ≤ 0.5773 * 1.2021 := mul_le_mul hg1.le hz1.le (by linarith) (by norm_num)
  have a4 : s ^ 2 ≤ 1.6449345 ^ 2 := pow_le_pow_left₀ hs hs1.le 2
  have a5 : g ^ 2 ≤ 0.5773 ^ 2 := pow_le_pow_left₀ hg hg1.le 2
  have b1 : 0.5772 ^ 3 ≤ g ^ 3 := pow_le_pow_left₀ (by norm_num) hg0.le 3
  have b2 : 0.5772 * 1.6449333 ≤ g * s := mul_le_mul hg0.le hs0.le (by norm_num) hg
  have b5 : 0.5772 ^ 2 ≤ g ^ 2 := pow_le_pow_left₀ (by norm_num) hg0.le 2
  have a6 : g ^ 3 ≤ 0.5773 ^ 3 := pow_le_pow_left₀ hg hg1.le 3
  have a7 : g * s ≤ 0.5773 * 1.6449345 := mul_le_mul hg1.le hs1.le hs (by norm_num)
  -- The coefficient bounds.
  have c3 : 0 ≤ 16 - 8 * g ∧ 16 - 8 * g ≤ 16 := ⟨by linarith, by linarith⟩
  have c2 : 24 * g ^ 2 + 12 * s - 96 * g + 64 ≤ 72 := by norm_num at a5 ⊢; linarith
  have c1 : 0 ≤ -32 * g ^ 3 - 48 * g * s - 16 * z + 192 * g ^ 2 + 96 * s - 256 * g ∧
      -32 * g ^ 3 - 48 * g * s - 16 * z + 192 * g ^ 2 + 96 * s - 256 * g ≤ 144 := by
    norm_num at a5 a6 a7 b1 b2 b5 ⊢
    constructor <;> nlinarith
  have c0 : 16 * g ^ 4 + 48 * g ^ 2 * s + 32 * g * z + 84 / 5 * s ^ 2 - 128 * g ^ 3 -
      192 * g * s - 64 * z + 256 * g ^ 2 + 128 * s ≤ 108 := by
    norm_num at a1 a2 a3 a4 a5 b1 b2 ⊢
    nlinarith
  -- `P(Y) ≤ P(|Y|) ≤ (4/3)(|Y| + 3)⁴`.
  set A := |Y| with hA
  have hA0 : 0 ≤ A := abs_nonneg Y
  have h4 : Y ^ 4 = A ^ 4 := by rw [hA, ← abs_pow, abs_of_nonneg (by positivity)]
  have h2 : Y ^ 2 = A ^ 2 := by rw [hA, sq_abs]
  have h3 : Y ^ 3 ≤ A ^ 3 := by rw [hA, ← abs_pow]; exact le_abs_self _
  have h1 : Y ≤ A := le_abs_self Y
  rw [h4, h2]
  have e3 := mul_le_mul_of_nonneg_left h3 c3.1
  have e1 := mul_le_mul_of_nonneg_left h1 c1.1
  have f3 := mul_le_mul_of_nonneg_right c3.2 (pow_nonneg hA0 3)
  have f2 := mul_le_mul_of_nonneg_right c2 (pow_nonneg hA0 2)
  have f1 := mul_le_mul_of_nonneg_right c1.2 hA0
  nlinarith [pow_nonneg hA0 4]

-- The coefficients `β_k(Y)` of `B(Y + w) = ∑_k β_k(Y) w^k`, `B(L) = L²(L + 8)²/96`.
private noncomputable def β (Y : ℝ) : ℕ → ℝ
  | 0 => (Y ^ 4 + 16 * Y ^ 3 + 64 * Y ^ 2) / 96
  | 1 => (4 * Y ^ 3 + 48 * Y ^ 2 + 128 * Y) / 96
  | 2 => (6 * Y ^ 2 + 48 * Y + 64) / 96
  | 3 => (4 * Y + 16) / 96
  | 4 => 1 / 96
  | _ => 0

private theorem B_eq (Y w : ℝ) :
    (Y + w) ^ 2 * (Y + w + 8) ^ 2 / 96 = ∑ k ∈ Finset.range 5, β Y k * w ^ k := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, β]
  ring

-- The Γ measure twice.
private noncomputable def ν : Fin 2 → Measure ℝ := fun _ => gammaMeasure

-- `φ_a(t) = t^{-1/2} (-log t)^a`.
private noncomputable def φ (a : ℕ) (t : ℝ) : ℝ := t ^ (-(1 / 2 : ℝ)) * (-Real.log t) ^ a

-- The moments `m_a = ∫_0^∞ (log u)^a e^{-u} du` for `a ≤ 4`.
private noncomputable def m (a : ℕ) : ℝ := ∫ u in Ioi 0, Real.log u ^ a * Real.exp (-u)

private theorem m_values :
    m 0 = 1 ∧ m 1 = -Real.eulerMascheroniConstant ∧
      m 2 = Real.eulerMascheroniConstant ^ 2 + Real.pi ^ 2 / 6 ∧
      m 3 = -Real.eulerMascheroniConstant ^ 3 - Real.eulerMascheroniConstant * Real.pi ^ 2 / 2 -
        2 * (riemannZeta 3).re ∧
      m 4 = Real.eulerMascheroniConstant ^ 4 + Real.eulerMascheroniConstant ^ 2 * Real.pi ^ 2 +
        8 * Real.eulerMascheroniConstant * (riemannZeta 3).re + 3 * Real.pi ^ 4 / 20 := by
  obtain ⟨h2, h3, h4⟩ := Complex.integral_log_pow_mul_exp_neg_two_three_four
  refine ⟨?_, ?_, h2, h3, h4⟩
  · simp only [m, pow_zero, one_mul]; exact integral_exp_neg_Ioi_zero
  · simp only [m, pow_one]; rw [Real.eulerMascheroniConstant_eq_neg_integral_log, neg_neg]

-- `d^{-1/2} M^{1/2} (U/(dM))^{-1/2} = M/√U`.
private theorem const_eq {d M U : ℝ} (hd : 0 < d) (hM : 0 < M) (hU : 0 < U) :
    d ^ (-(1 / 2 : ℝ)) * M ^ (1 / 2 : ℝ) * (U / (d * M)) ^ (-(1 / 2 : ℝ)) = M / √U := by
  rw [Real.rpow_neg hd.le, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow,
    ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, Real.sqrt_div' _ (by positivity),
    Real.sqrt_mul hd.le]
  have hsd : 0 < √d := Real.sqrt_pos.2 hd
  have hsM : 0 < √M := Real.sqrt_pos.2 hM
  have hsU : 0 < √U := Real.sqrt_pos.2 hU
  field_simp
  exact Real.sq_sqrt hM.le

end OesterlePropositionOneJOne

open OesterlePropositionOneJOne

/-- **Oesterlé's Proposition 1 a): the bound for `J₁`.** Let `d, M, U > 0`, put
`γ(s) = M^s Γ(s)²`, let `σ > 1/2` and let `h` be a natural number (for instance the class
number). Then
$$J_1 = h^2 \int_{\sigma-i\infty}^{\sigma+i\infty} d^{s - 1/2} \gamma(s + \tfrac12) U^{-s} s^2
  (s - \tfrac12)^{-5}\,\frac{ds}{2\pi i} \le c_4 \frac{h^2}{\sqrt U}
  \Bigl(\Bigl|\log\frac{dM}{U}\Bigr| + 3\Bigr)^4, \qquad c_4 = \frac{M}{72}.$$
Oesterlé prints `c₄ = M/96`, which fails at `dM = U`.

Here the line integral is `(2π)⁻¹ ∫_ℝ … dt` on `s = σ + it`, and `≤` is the order of
`ComplexOrder` (so `J₁` is real). `J₁` is the integral (3.4.4) of
`MetaMathlibExt.dominatingIntegral_le_threeIntegrals`.

Source: recomputed; it is Oesterlé's Proposition 1 a) with the constant corrected,
J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki exposé
631, Astérisque 121–122 (1985), 309–323, §3.4, Proposition 1 and its proof (pp. 317–318). -/
theorem oesterle_jOne_le (h : ℕ) {d M U : ℝ} (hd : 0 < d) (hM : 0 < M) (hU : 0 < U) {σ : ℝ}
    (hσ : 1 / 2 < σ) :
    (h : ℂ) ^ 2 * ((1 / (2 * Real.pi)) • ∫ t : ℝ,
        (d : ℂ) ^ ((σ : ℂ) + t * I - 1 / 2) *
          ((M : ℂ) ^ ((σ : ℂ) + t * I + 1 / 2) * Gamma ((σ : ℂ) + t * I + 1 / 2) ^ 2) *
          (U : ℂ) ^ (-((σ : ℂ) + t * I)) * ((σ : ℂ) + t * I) ^ 2 *
          (((σ : ℂ) + t * I - 1 / 2) ^ 5)⁻¹) ≤
      ((M / 72 * h ^ 2 / √U * (|Real.log (d * M / U)| + 3) ^ 4 : ℝ) : ℂ) := by
  set y : ℝ := U / (d * M) with hydef
  have hy : 0 < y := by positivity
  set c : ℝ := d ^ (-(1 / 2 : ℝ)) * M ^ (1 / 2 : ℝ) with hcdef
  have hc : 0 < c := by positivity
  set Y : ℝ := Real.log (d * M / U) with hYdef
  have hYy : Real.log y⁻¹ = Y := by rw [hydef, inv_div]
  set G : ℂ → ℂ := fun s => s ^ 2 * ((s - 1 / 2) ^ 5)⁻¹ with hGdef
  -- The kernel is integrable on the line.
  have hG : Integrable fun t : ℝ => G ((σ : ℂ) + t * I) := by
    have i3 := MellinInversePowerOfLinear.integrable_inv_sub_pow_vertical (m := 3) (by norm_num) hσ
    have i4 := MellinInversePowerOfLinear.integrable_inv_sub_pow_vertical (m := 4) (by norm_num) hσ
    have i5 := MellinInversePowerOfLinear.integrable_inv_sub_pow_vertical (m := 5) (by norm_num) hσ
    refine ((i3.add i4).add (i5.const_mul (1 / 4))).congr
      (Filter.Eventually.of_forall fun t => ?_)
    have hne : (σ : ℂ) + t * I - ((1 / 2 : ℝ) : ℂ) ≠ 0 := fun h => by
      have := congrArg re h; simp at this; linarith
    simp only [hGdef, Pi.add_apply]
    push_cast at hne ⊢
    field_simp
    ring
  obtain ⟨-, hint2, hform⟩ := mellinInv_prod_transform_mul G hG ν
    (fun _ => integrableOn_gammaMeasure (by linarith)) hy
  -- The integrand is `c y^{-s} Γ̂(s)² G(s)`.
  have hpt : ∀ t : ℝ, (d : ℂ) ^ ((σ : ℂ) + t * I - 1 / 2) *
      ((M : ℂ) ^ ((σ : ℂ) + t * I + 1 / 2) * Gamma ((σ : ℂ) + t * I + 1 / 2) ^ 2) *
      (U : ℂ) ^ (-((σ : ℂ) + t * I)) * ((σ : ℂ) + t * I) ^ 2 *
      (((σ : ℂ) + t * I - 1 / 2) ^ 5)⁻¹ = (c : ℂ) * ((y : ℂ) ^ (-((σ : ℂ) + t * I)) •
        ((∏ j, ∫ u in Ioi 0, (u : ℂ) ^ (-((σ : ℂ) + t * I)) ∂ν j) * G ((σ : ℂ) + t * I))) := by
    intro t
    have hk := kernel_split hd hM hU ((σ : ℂ) + t * I)
    rw [Fin.prod_univ_two]
    simp only [ν]
    rw [transform_gammaMeasure (by simp; linarith), smul_eq_mul, hGdef]
    simp only
    rw [hcdef, hydef]
    linear_combination (Gamma ((σ : ℂ) + t * I + 1 / 2) ^ 2 * ((σ : ℂ) + t * I) ^ 2 *
      (((σ : ℂ) + t * I - 1 / 2) ^ 5)⁻¹) * hk
  have hkey : (1 / (2 * Real.pi)) • ∫ t : ℝ, (d : ℂ) ^ ((σ : ℂ) + t * I - 1 / 2) *
      ((M : ℂ) ^ ((σ : ℂ) + t * I + 1 / 2) * Gamma ((σ : ℂ) + t * I + 1 / 2) ^ 2) *
      (U : ℂ) ^ (-((σ : ℂ) + t * I)) * ((σ : ℂ) + t * I) ^ 2 *
      (((σ : ℂ) + t * I - 1 / 2) ^ 5)⁻¹ =
      (c : ℂ) * mellinInv σ (fun s => (∏ j, ∫ u in Ioi 0, (u : ℂ) ^ (-s) ∂ν j) * G s) y := by
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_const_mul, mellinInv,
      mul_smul_comm]
  rw [hkey, hform]
  -- The measure `P` and positivity.
  set P : Measure (Fin 2 → ℝ) := Measure.pi fun j => (ν j).restrict (Ioi 0) with hP
  have : ∀ j, SigmaFinite ((ν j).restrict (Ioi 0)) := fun j =>
    sigmaFinite_restrict_Ioi_of_integrableOn_rpow
      (integrableOn_gammaMeasure (σ := 1) (by norm_num))
  have : SigmaFinite (gammaMeasure.restrict (Ioi 0)) :=
    sigmaFinite_restrict_Ioi_of_integrableOn_rpow (integrableOn_gammaMeasure (σ := 1) (by norm_num))
  have hposP : ∀ᵐ t ∂P, ∀ j, 0 < t j := by
    rw [ae_all_iff]
    exact fun j => Measure.tendsto_eval_ae_ae.eventually (ae_restrict_mem measurableSet_Ioi)
  -- (3.4.7): `H(z)` is real and at most `z^{-1/2} B(log(1/z))`.
  have hH : ∀ z : ℝ, 0 < z → mellinInv σ G z = ((mellinInv σ G z).re : ℂ) ∧
      (mellinInv σ G z).re ≤ √z⁻¹ * Real.log z⁻¹ ^ 2 * (Real.log z⁻¹ + 8) ^ 2 / 96 := by
    intro z hz
    obtain ⟨h1, h2⟩ := mellinInv_sq_mul_inv_sub_half_pow_five hσ (inv_pos.2 hz)
    rw [inv_inv] at h1 h2
    refine ⟨by rw [h1, ofReal_re], ?_⟩
    rw [h1, ofReal_re]
    exact Complex.real_le_real.1 (h1 ▸ h2)
  -- The bounding function, a finite sum of products.
  set F : (Fin 2 → ℝ) → ℝ := fun t => ∑ k ∈ Finset.range 5, ∑ i ∈ Finset.range (k + 1),
    y ^ (-(1 / 2 : ℝ)) * β Y k * (k.choose i : ℝ) * ∏ j : Fin 2, φ (![i, k - i] j) (t j) with hF
  have hmom := fun a => moment a
  have hFint : Integrable F P := by
    refine integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun i _ => ?_
    exact (Integrable.fintype_prod (f := fun j => φ (![i, k - i] j)) fun j =>
      (hmom _).1).const_mul _
  have hle : ∀ t : Fin 2 → ℝ, (∀ j, 0 < t j) → (mellinInv σ G (y * ∏ j, t j)).re ≤ F t := by
    intro t ht
    have hz : 0 < y * ∏ j, t j := mul_pos hy (Finset.prod_pos fun j _ => ht j)
    refine (hH _ hz).2.trans (le_of_eq ?_)
    rw [Fin.prod_univ_two]
    have h0 := ht 0
    have h1 := ht 1
    have hlog : Real.log (y * (t 0 * t 1))⁻¹ = Y + (-Real.log (t 0) + -Real.log (t 1)) := by
      rw [mul_inv, Real.log_mul (by positivity) (by positivity), hYy, mul_inv,
        Real.log_mul (by positivity) (by positivity), Real.log_inv, Real.log_inv]
    have hsq : √(y * (t 0 * t 1))⁻¹ =
        y ^ (-(1 / 2 : ℝ)) * (t 0 ^ (-(1 / 2 : ℝ)) * t 1 ^ (-(1 / 2 : ℝ))) := by
      rw [Real.sqrt_eq_rpow, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
        Real.mul_rpow hy.le (by positivity), Real.mul_rpow h0.le h1.le]
    rw [hlog, hsq, mul_assoc, mul_div_assoc, B_eq, hF]
    simp only [Finset.mul_sum, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, φ]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [add_pow, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  -- The integral of `F`.
  have hFval : ∫ t, F t ∂P = y ^ (-(1 / 2 : ℝ)) * ∑ k ∈ Finset.range 5, β Y k *
      ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (m i * m (k - i)) := by
    rw [hP]
    simp only [hF, ν]
    rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun i _ =>
      (Integrable.fintype_prod (f := fun j => φ (![i, k - i] j)) fun j => (hmom _).1).const_mul _]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_finsetSum _ fun i _ =>
      (Integrable.fintype_prod (f := fun j => φ (![i, k - i] j)) fun j => (hmom _).1).const_mul _]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, integral_fintype_prod_eq_prod (E := fun _ => ℝ)
      (f := fun j => φ (![i, k - i] j)), Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show (fun t => φ i t) = fun t => t ^ (-(1 / 2 : ℝ)) * (-Real.log t) ^ i from rfl,
      show (fun t => φ (k - i) t) = fun t => t ^ (-(1 / 2 : ℝ)) * (-Real.log t) ^ (k - i) from rfl,
      (hmom i).2, (hmom (k - i)).2]
    simp only [m]
    ring
  -- The sum is `P(Y)/96`.
  obtain ⟨m0, m1, m2, m3, m4⟩ := m_values
  set g := Real.eulerMascheroniConstant with hg
  set z := (riemannZeta 3).re with hz
  have hsum : ∑ k ∈ Finset.range 5, β Y k *
      ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (m i * m (k - i)) =
      (Y ^ 4 + (16 - 8 * g) * Y ^ 3 + (24 * g ^ 2 + 12 * (Real.pi ^ 2 / 6) - 96 * g + 64) * Y ^ 2 +
        (-32 * g ^ 3 - 48 * g * (Real.pi ^ 2 / 6) - 16 * z + 192 * g ^ 2 +
          96 * (Real.pi ^ 2 / 6) - 256 * g) * Y +
        (16 * g ^ 4 + 48 * g ^ 2 * (Real.pi ^ 2 / 6) + 32 * g * z +
          84 / 5 * (Real.pi ^ 2 / 6) ^ 2 - 128 * g ^ 3 - 192 * g * (Real.pi ^ 2 / 6) - 64 * z +
          256 * g ^ 2 + 128 * (Real.pi ^ 2 / 6))) / 96 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, β, Nat.choose, m0, m1, m2, m3, m4,
      Nat.sub_self, Nat.succ_sub_succ_eq_sub, tsub_zero]
    norm_num [m0, m1, m2, m3, m4]
    ring
  -- The numerical bound.
  have hpoly := poly_le (g := g) (s := Real.pi ^ 2 / 6) (z := z)
    Real.eulerMascheroniConstant_mem_Ioo_decimal.1 Real.eulerMascheroniConstant_mem_Ioo_decimal.2
    (by nlinarith [Real.pi_gt_d6]) (by nlinarith [Real.pi_lt_d6, Real.pi_gt_d6])
    riemannZeta_three_re_mem_Ioo_decimal.1 riemannZeta_three_re_mem_Ioo_decimal.2 Y
  -- Assembling.
  have hreal : ∫ t, mellinInv σ G (y * ∏ j, t j) ∂P =
      ((∫ t, (mellinInv σ G (y * ∏ j, t j)).re ∂P : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    exact integral_congr_ae (hposP.mono fun t ht =>
      (hH _ (mul_pos hy (Finset.prod_pos fun j _ => ht j))).1)
  have hmono : ∫ t, (mellinInv σ G (y * ∏ j, t j)).re ∂P ≤ ∫ t, F t ∂P :=
    integral_mono_ae hint2.re hFint (hposP.mono fun t ht => hle t ht)
  rw [hreal, show (h : ℂ) ^ 2 * ((c : ℂ) * ((∫ t, (mellinInv σ G (y * ∏ j, t j)).re ∂P : ℝ) : ℂ)) =
    (((h : ℝ) ^ 2 * (c * ∫ t, (mellinInv σ G (y * ∏ j, t j)).re ∂P) : ℝ) : ℂ) by push_cast; ring,
    Complex.real_le_real]
  have hcy := const_eq hd hM hU
  rw [← hcdef, ← hydef] at hcy
  calc (h : ℝ) ^ 2 * (c * ∫ t, (mellinInv σ G (y * ∏ j, t j)).re ∂P)
      ≤ (h : ℝ) ^ 2 * (c * ∫ t, F t ∂P) := by gcongr
    _ = (h : ℝ) ^ 2 * (M / √U) * (∑ k ∈ Finset.range 5, β Y k *
          ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (m i * m (k - i))) := by
        rw [hFval, ← hcy]; ring
    _ ≤ (h : ℝ) ^ 2 * (M / √U) * (4 / 3 * (|Y| + 3) ^ 4 / 96) := by
        rw [hsum]; gcongr
    _ = M / 72 * h ^ 2 / √U * (|Real.log (d * M / U)| + 3) ^ 4 := by
        rw [hYdef]; ring

end MetaMathlibExt
