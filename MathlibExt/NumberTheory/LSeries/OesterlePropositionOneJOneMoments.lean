/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LSeries.OesterleDominatingSeriesBound
public import MathlibExt.Analysis.SpecialFunctions.Gamma.IteratedDerivOne
import Mathlib.NumberTheory.Harmonic.GammaDeriv

/-!
# The moments behind Oesterlé's Proposition 1 a)

Helpers for `MathlibExt.NumberTheory.LSeries.OesterlePropositionOneJOne`, which reaches them with
`import all`; every declaration here is private.

* `moment`: the moments of the Γ measure, `∫ t^{-1/2} (-log t)^a dμ_Γ = ∫_0^∞ (log u)^a e^{-u} du`,
  by the substitution `t = 1/u`.
* `m_values`: these moments `m_a` for `a ≤ 4`, in terms of `γ`, `π` and `ζ(3)`.
* `poly_le`: the quartic `P(Y)` built from them is at most `(4/3)(|Y| + 3)⁴` when `γ`, `ζ(2)` and
  `ζ(3)` lie in their decimal ranges.
* `β`, `B_eq`: the expansion `B(Y + w) = ∑_k β_k(Y) w^k` of `B(L) = L²(L + 8)²/96`.
-/

@[expose] public section

-- Every declaration here is private, for `OesterlePropositionOneJOne` to reach with `import all`.
set_option linter.privateModule false

namespace MetaMathlibExt

open Complex MeasureTheory Set OesterleDominatingSeriesBound
open scoped ComplexOrder

namespace OesterlePropositionOneJOne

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

end OesterlePropositionOneJOne

end MetaMathlibExt
