/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Coalescent.BolthausenSznitmanSFS
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Tests for the integrals of the Bolthausen–Sznitman site frequency spectrum

For two genes the Bolthausen–Sznitman coalescent merges its two singletons after an exponential
time `T` of mean `1`, so `ℓ_{2,1} = 2 T`, `E[ℓ_{2,1}] = 2` and `E[ℓ_{2,1}²] = 8`. The integrals of
`BolthausenSznitmanSFS` reproduce these values: `L₁(2, 1) = 1`, so `E[ℓ_{2,1}] = 2 L₁(2, 1)`, and
`L₂(2, 1, 1) = 1` and `L₃(2, 1, 1) = 2`, so `E[ℓ_{2,1}²] = 2 · 2 L₂(2, 1, 1) + 2 L₃(2, 1, 1)`, with
the factor `2` of the diagonal on the `L₂` term (without it the sum would be `6`).

For `f₁`: `f₁(1 / 2) = 4 ∫₀¹ sin(π p) / (π p) dp`, since at `u = 1 / 2` the powers of the
integrand combine into `(1 / 2) ^ (-2) = 4`; and, for `u ∈ (0, 1)`, the source's form
`f₁(u) = (u (1 - u))⁻¹ ∫₀¹ ((1 - u) / u) ^ p sin(π p) / (π p) dp`, which pins which factor of the
integrand carries which exponent. Also `G(0) = 2 / π²`.
-/

@[expose] public section

open Real MeasureTheory intervalIntegral Set
open scoped Interval

namespace DomainsTest.Biology.PopulationGenetics.Coalescent.BolthausenSznitmanSFS

open Domains.Biology.PopulationGenetics.Coalescent.BolthausenSznitmanSFS

/-- `L₁(2, 1) = 1`: the integrand is `Γ(1 - p) Γ(1 + p) / (Γ(1 - p) Γ(1 + p)) = 1` on `(0, 1)`. -/
theorem L₁_two_one : L₁ 2 1 = 1 := by
  have h : ∀ᵐ p ∂volume, p ∈ Ι (0 : ℝ) 1 →
      Gamma ((1 : ℕ) - p) / Gamma ((1 : ℕ) + 1) *
          (Gamma ((2 : ℕ) - (1 : ℕ) + p) / Gamma ((2 : ℕ) - (1 : ℕ) + 1)) /
        (Gamma (1 - p) * Gamma (1 + p)) = 1 := by
    filter_upwards [Measure.ae_ne volume 1] with p hp1 hp
    rw [uIoc_of_le zero_le_one] at hp
    have hlt : p < 1 := lt_of_le_of_ne hp.2 hp1
    have h1 : Gamma (1 - p) ≠ 0 := (Gamma_pos_of_pos (by linarith)).ne'
    have h2 : Gamma (1 + p) ≠ 0 := (Gamma_pos_of_pos (by linarith [hp.1])).ne'
    push_cast
    rw [show (2 : ℝ) - 1 + p = 1 + p by ring, show (2 : ℝ) - 1 + 1 = 2 by norm_num,
      show (1 : ℝ) + 1 = 2 by norm_num, Gamma_two]
    field_simp
  rw [L₁, integral_congr_ae h, intervalIntegral.integral_const]
  simp

/-- `L₂(2, 1, 1) = 1`: for `0 < p₂ < p₁ < 1` the integrand is `1 / p₁`, so the inner integral
over `p₂ ∈ (0, p₁)` is `1`. -/
theorem L₂_two_one_one : L₂ 2 1 1 = 1 := by
  have hin : ∀ p₁ : ℝ, 0 < p₁ → p₁ < 1 → ∀ᵐ p₂ ∂volume, p₂ ∈ Ι (0 : ℝ) p₁ →
      Gamma ((1 : ℕ) - p₁) / Gamma ((1 : ℕ) + 1) *
          (Gamma ((1 : ℕ) - (1 : ℕ) + p₁ - p₂) / Gamma ((1 : ℕ) - (1 : ℕ) + 1)) *
          (Gamma ((2 : ℕ) - (1 : ℕ) + p₂) / Gamma ((2 : ℕ) - (1 : ℕ) + 1)) /
        (p₁ * Gamma (1 - p₁) * Gamma (p₁ - p₂) * Gamma (p₂ + 1)) = 1 / p₁ := by
    intro p₁ h0 h1
    filter_upwards [Measure.ae_ne volume p₁] with p₂ hne hp
    rw [uIoc_of_le h0.le] at hp
    have hlt : p₂ < p₁ := lt_of_le_of_ne hp.2 hne
    have g1 : Gamma (1 - p₁) ≠ 0 := (Gamma_pos_of_pos (by linarith)).ne'
    have g2 : Gamma (p₁ - p₂) ≠ 0 := (Gamma_pos_of_pos (by linarith)).ne'
    have g3 : Gamma (p₂ + 1) ≠ 0 := (Gamma_pos_of_pos (by linarith [hp.1])).ne'
    push_cast
    rw [show (1 : ℝ) - 1 + p₁ - p₂ = p₁ - p₂ by ring, show (1 : ℝ) - 1 + 1 = 1 by norm_num,
      show (2 : ℝ) - 1 + p₂ = p₂ + 1 by ring, show (2 : ℝ) - 1 + 1 = 2 by norm_num,
      show (1 : ℝ) + 1 = 2 by norm_num, Gamma_two, Gamma_one]
    field_simp
  have hout : ∀ᵐ p₁ ∂volume, p₁ ∈ Ι (0 : ℝ) 1 →
      (∫ p₂ in (0 : ℝ)..p₁, Gamma ((1 : ℕ) - p₁) / Gamma ((1 : ℕ) + 1) *
          (Gamma ((1 : ℕ) - (1 : ℕ) + p₁ - p₂) / Gamma ((1 : ℕ) - (1 : ℕ) + 1)) *
          (Gamma ((2 : ℕ) - (1 : ℕ) + p₂) / Gamma ((2 : ℕ) - (1 : ℕ) + 1)) /
        (p₁ * Gamma (1 - p₁) * Gamma (p₁ - p₂) * Gamma (p₂ + 1))) = 1 := by
    filter_upwards [Measure.ae_ne volume 1] with p₁ hne hp
    rw [uIoc_of_le zero_le_one] at hp
    have hlt : p₁ < 1 := lt_of_le_of_ne hp.2 hne
    rw [integral_congr_ae (hin p₁ hp.1 hlt), intervalIntegral.integral_const, smul_eq_mul,
      sub_zero, mul_one_div_cancel hp.1.ne']
  rw [L₂, integral_congr_ae hout, intervalIntegral.integral_const]
  simp

/-- For `0 < p₁ < 1`, `∫₀¹ dp₂ / (p₁ ∨ p₂) = 1 + log (1 / p₁)`. -/
theorem integral_one_div_max {p₁ : ℝ} (h0 : 0 < p₁) (h1 : p₁ < 1) :
    ∫ p₂ in (0 : ℝ)..1, 1 / max p₁ p₂ = 1 + log (1 / p₁) := by
  have hc : Continuous fun p₂ : ℝ => 1 / max p₁ p₂ :=
    continuous_const.div (continuous_const.max continuous_id) fun x =>
      (h0.trans_le (le_max_left p₁ x)).ne'
  rw [← integral_add_adjacent_intervals (hc.intervalIntegrable 0 p₁)
    (hc.intervalIntegrable p₁ 1)]
  have hleft : ∫ p₂ in (0 : ℝ)..p₁, 1 / max p₁ p₂ = ∫ _ in (0 : ℝ)..p₁, 1 / p₁ :=
    integral_congr fun x hx => by
      rw [uIcc_of_le h0.le] at hx
      simp only [max_eq_left hx.2]
  have hright : ∫ p₂ in p₁..1, 1 / max p₁ p₂ = ∫ p₂ in p₁..1, 1 / p₂ :=
    integral_congr fun x hx => by
      rw [uIcc_of_le h1.le] at hx
      simp only [max_eq_right hx.1]
  rw [hleft, hright, intervalIntegral.integral_const, smul_eq_mul, sub_zero,
    mul_one_div_cancel h0.ne', integral_one_div_of_pos h0 one_pos]

/-- `L₃(2, 1, 1) = 2`: for `p₁, p₂ ∈ (0, 1)` the integrand is `1 / (p₁ ∨ p₂)`, the inner integral
is `1 + log (1 / p₁)` (`integral_one_div_max`), and `∫₀¹ (1 - log p₁) dp₁ = 2`. -/
theorem L₃_two_one_one : L₃ 2 1 1 = 2 := by
  have hin : ∀ p₁ : ℝ, 0 < p₁ → p₁ < 1 → ∀ᵐ p₂ ∂volume, p₂ ∈ Ι (0 : ℝ) 1 →
      Gamma ((1 : ℕ) - p₁) / Gamma ((1 : ℕ) + 1) * (Gamma ((1 : ℕ) - p₂) / Gamma ((1 : ℕ) + 1)) *
          (Gamma ((2 : ℕ) - (1 : ℕ) - (1 : ℕ) + p₁ + p₂) /
            Gamma ((2 : ℕ) - (1 : ℕ) - (1 : ℕ) + 1)) /
        (Gamma (1 - p₁) * Gamma (1 - p₂) * max p₁ p₂ * Gamma (p₁ + p₂)) = 1 / max p₁ p₂ := by
    intro p₁ h0 h1
    filter_upwards [Measure.ae_ne volume 1] with p₂ hne hp
    rw [uIoc_of_le zero_le_one] at hp
    have hlt : p₂ < 1 := lt_of_le_of_ne hp.2 hne
    have g1 : Gamma (1 - p₁) ≠ 0 := (Gamma_pos_of_pos (by linarith)).ne'
    have g2 : Gamma (1 - p₂) ≠ 0 := (Gamma_pos_of_pos (by linarith)).ne'
    have g3 : Gamma (p₁ + p₂) ≠ 0 := (Gamma_pos_of_pos (by linarith [hp.1])).ne'
    have hm : max p₁ p₂ ≠ 0 := (h0.trans_le (le_max_left p₁ p₂)).ne'
    push_cast
    rw [show (2 : ℝ) - 1 - 1 + p₁ + p₂ = p₁ + p₂ by ring, show (2 : ℝ) - 1 - 1 + 1 = 1 by norm_num,
      show (1 : ℝ) + 1 = 2 by norm_num, Gamma_two, Gamma_one]
    field_simp
  have hout : ∀ᵐ p₁ ∂volume, p₁ ∈ Ι (0 : ℝ) 1 →
      (∫ p₂ in (0 : ℝ)..1, Gamma ((1 : ℕ) - p₁) / Gamma ((1 : ℕ) + 1) *
          (Gamma ((1 : ℕ) - p₂) / Gamma ((1 : ℕ) + 1)) *
          (Gamma ((2 : ℕ) - (1 : ℕ) - (1 : ℕ) + p₁ + p₂) /
            Gamma ((2 : ℕ) - (1 : ℕ) - (1 : ℕ) + 1)) /
        (Gamma (1 - p₁) * Gamma (1 - p₂) * max p₁ p₂ * Gamma (p₁ + p₂))) = 1 - log p₁ := by
    filter_upwards [Measure.ae_ne volume 1] with p₁ hne hp
    rw [uIoc_of_le zero_le_one] at hp
    have hlt : p₁ < 1 := lt_of_le_of_ne hp.2 hne
    rw [integral_congr_ae (hin p₁ hp.1 hlt), integral_one_div_max hp.1 hlt, one_div, log_inv,
      sub_eq_add_neg]
  rw [L₃, integral_congr_ae hout, intervalIntegral.integral_sub intervalIntegrable_const
    intervalIntegrable_log', intervalIntegral.integral_const, integral_log_from_zero]
  norm_num

/-- For two genes, `E[ℓ_{2,1}] = 2 L₁(2, 1) = 2`, the mean of `2 T`. -/
example : 2 * L₁ 2 1 = 2 := by
  rw [L₁_two_one, mul_one]

/-- For two genes, `E[ℓ_{2,1}²] = 2 · 2 L₂(2, 1, 1) + 2 L₃(2, 1, 1) = 8`, the second moment of
`2 T`, with the factor `2` of the diagonal `b₁ = b₂` on the `L₂` term. -/
example : 2 * 2 * L₂ 2 1 1 + 2 * L₃ 2 1 1 = 8 := by
  rw [L₂_two_one_one, L₃_two_one_one]
  norm_num

/-- Without the factor `2` of the diagonal, the formula would give `6`, not `E[(2 T)²] = 8`. -/
example : 2 * L₂ 2 1 1 + 2 * L₃ 2 1 1 = 6 := by
  rw [L₂_two_one_one, L₃_two_one_one]
  norm_num

/-- `f₁(1 / 2) = 4 ∫₀¹ sin(π p) / (π p) dp`: at `u = 1 / 2` the two powers of the integrand
combine into `(1 / 2) ^ (-1 - p) * (1 / 2) ^ (p - 1) = (1 / 2) ^ (-2) = 4`. This pins the sum of
the two exponents and the factor `sin(π p) / (π p)`; `f₁_eq_mul_integral_div_rpow` pins which
factor carries which exponent. -/
theorem f₁_half : f₁ (1 / 2) = 4 * ∫ p in (0 : ℝ)..1, sin (π * p) / (π * p) := by
  rw [f₁, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun p _ => ?_
  have h : (1 / 2 : ℝ) ^ (-1 - p) * (1 - 1 / 2) ^ (p - 1) = 4 := by
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 2), show -1 - p + (p - 1) = -(2 : ℝ) by ring,
      Real.rpow_neg (by norm_num), Real.rpow_two]
    norm_num
  simp only [h]

/-- For `u ∈ (0, 1)`, `f₁(u) = (u (1 - u))⁻¹ ∫₀¹ ((1 - u) / u) ^ p sin(π p) / (π p) dp`, the form in
which the source studies `f₁` as `u ↑ 1` (proof of Theorem 3.4); it pins which factor of the
integrand carries which exponent. -/
theorem f₁_eq_mul_integral_div_rpow {u : ℝ} (h0 : 0 < u) (h1 : u < 1) :
    f₁ u = (u * (1 - u))⁻¹ * ∫ p in (0 : ℝ)..1, ((1 - u) / u) ^ p * (sin (π * p) / (π * p)) := by
  rw [f₁, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun p _ => ?_
  have hv : 0 < 1 - u := sub_pos.2 h1
  have h : u ^ (-1 - p) * (1 - u) ^ (p - 1) = (u * (1 - u))⁻¹ * ((1 - u) / u) ^ p := by
    have hup : 0 < u ^ p := Real.rpow_pos_of_pos h0 p
    rw [Real.rpow_sub h0, Real.rpow_neg_one, Real.rpow_sub hv, Real.rpow_one,
      Real.div_rpow hv.le h0.le]
    field_simp
  rw [h, mul_assoc]

/-- `G(0) = 2 / π²`. -/
theorem G_zero : G 0 = 2 / π ^ 2 := by
  norm_num [G]

end DomainsTest.Biology.PopulationGenetics.Coalescent.BolthausenSznitmanSFS
