/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.SIRPeak
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.NormNum

/-!
# Tests for SIR peak prevalence and peak time

Corollaries of the peak theorem: the infectious integral over `[0, 1]` is positive, the
peak lies below the initial non-removed mass, any two threshold crossings agree in value,
the transformed prevalence is positive on the whole range, the susceptible formula in
integrating-factor form, the small-seed limit along explicit sequences for `R₀ = 2`, and
the peak-height value for `R₀ = 2`, `S₀ = 3/4`, `I₀ = 1/4`.

Source: M. Sadeghi, J. M. Greene and E. D. Sontag, "Universal features of epidemic models
under social distancing guidelines", Annual Reviews in Control 51 (2021), 426–440,
Appendix A, equations (33)–(41), https://doi.org/10.1016/j.arcontrol.2021.04.004.
-/

namespace DomainsTest.Biology.SIRPeak

open Domains.Biology.SIRPeak
open MathlibExt.Biology.Epidemiology.SIR
open Filter Set
open scoped Topology

/-- The infectious integral over `[0, 1]` is positive along any admissible solution. -/
private theorem integral_pos_one (β γ : ℝ) (S I R : ℝ → ℝ)
    (hsol : IsSolution β γ 1 S I R) (hβ : 0 < β) (hγ : 0 < γ)
    (hS₀ : 0 < S 0) (hI₀ : 0 < I 0) (htotal : S 0 + I 0 + R 0 = 1)
    (hgrow : (β / γ)⁻¹ < S 0) :
    0 < ∫ s in (0:ℝ)..1, I s := by
  obtain ⟨hInt, hEpos, hlimt, hτ0, hτd, hmono, hrange, hform, hutime, hex, hlimc⟩ :=
    peak_and_timeChange β γ S I R hsol hβ hγ hS₀ hI₀ htotal hgrow
  have h01 : (fun t => ∫ s in (0:ℝ)..t, I s) 0 < (fun t => ∫ s in (0:ℝ)..t, I s) 1 :=
    hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr zero_le_one) zero_lt_one
  simpa using h01

/-- Peak prevalence is below the initial non-removed mass. -/
private theorem peak_below_initial (β γ : ℝ) (S I R : ℝ → ℝ)
    (hsol : IsSolution β γ 1 S I R) (hβ : 0 < β) (hγ : 0 < γ)
    (hS₀ : 0 < S 0) (hI₀ : 0 < I 0) (htotal : S 0 + I 0 + R 0 = 1)
    (hgrow : (β / γ)⁻¹ < S 0) :
    ∃ tp : ℝ, 0 < tp ∧ IsMaxOn I (Ici 0) tp ∧ I tp < I 0 + S 0 := by
  obtain ⟨hInt, hEpos, hlimt, hτ0, hτd, hmono, hrange, hform, hutime, hex, hlimc⟩ :=
    peak_and_timeChange β γ S I R hsol hβ hγ hS₀ hI₀ htotal hgrow
  obtain ⟨tp, htp_pos, hmax, hS, hI, hmem, hτ, htime, hiff⟩ := hex
  refine ⟨tp, htp_pos, hmax, ?_⟩
  have hI' : I tp = I 0 + S 0 - (β / γ)⁻¹ * (1 + Real.log (β / γ * S 0)) := hI
  rw [hI']
  have hR₀ : 0 < β / γ := div_pos hβ hγ
  have hRS : 1 < β / γ * S 0 := by
    have h := mul_lt_mul_of_pos_left hgrow hR₀
    rwa [mul_inv_cancel₀ (ne_of_gt hR₀)] at h
  have hlog : 0 < Real.log (β / γ * S 0) := Real.log_pos hRS
  have hpos : 0 < (β / γ)⁻¹ * (1 + Real.log (β / γ * S 0)) :=
    mul_pos (inv_pos.mpr hR₀) (by linarith)
  linarith

/-- Any two threshold crossings are both global maximizers, hence agree in value. -/
private theorem maximizers_agree (β γ : ℝ) (S I R : ℝ → ℝ)
    (hsol : IsSolution β γ 1 S I R) (hβ : 0 < β) (hγ : 0 < γ)
    (hS₀ : 0 < S 0) (hI₀ : 0 < I 0) (htotal : S 0 + I 0 + R 0 = 1)
    (hgrow : (β / γ)⁻¹ < S 0) (t₁ t₂ : ℝ) (ht₁ : t₁ ∈ Ici (0:ℝ)) (ht₂ : t₂ ∈ Ici (0:ℝ))
    (h1 : S t₁ = (β / γ)⁻¹) (h2 : S t₂ = (β / γ)⁻¹) : I t₁ = I t₂ := by
  obtain ⟨hInt, hEpos, hlimt, hτ0, hτd, hmono, hrange, hform, hutime, hex, hlimc⟩ :=
    peak_and_timeChange β γ S I R hsol hβ hγ hS₀ hI₀ htotal hgrow
  obtain ⟨tp, htp_pos, hmax, hS, hI, hmem, hτ, htime, hiff⟩ := hex
  have m1 : IsMaxOn I (Ici 0) t₁ := (hiff t₁ ht₁).mpr h1
  have m2 : IsMaxOn I (Ici 0) t₂ := (hiff t₂ ht₂).mpr h2
  exact le_antisymm (isMaxOn_iff.mp m2 t₁ ht₁) (isMaxOn_iff.mp m1 t₂ ht₂)

/-- The transformed prevalence is positive on the whole range. -/
private theorem transformed_pos (β γ : ℝ) (S I R : ℝ → ℝ)
    (hsol : IsSolution β γ 1 S I R) (hβ : 0 < β) (hγ : 0 < γ)
    (hS₀ : 0 < S 0) (hI₀ : 0 < I 0) (htotal : S 0 + I 0 + R 0 = 1)
    (hgrow : (β / γ)⁻¹ < S 0) :
    ∀ u ∈ Ico (0:ℝ) (∫ s in Ici (0:ℝ), I s),
      0 < I 0 + S 0 * (1 - Real.exp (-β * u)) - γ * u := by
  intro u hu
  obtain ⟨hInt, hEpos, hlimt, hτ0, hτd, hmono, hrange, hform, hutime, hex, hlimc⟩ :=
    peak_and_timeChange β γ S I R hsol hβ hγ hS₀ hI₀ htotal hgrow
  exact (hutime u hu).1

/-- The susceptible formula in integrating-factor form. -/
private theorem susceptible_integrating (β γ : ℝ) (S I R : ℝ → ℝ)
    (hsol : IsSolution β γ 1 S I R) (hβ : 0 < β) (hγ : 0 < γ)
    (hS₀ : 0 < S 0) (hI₀ : 0 < I 0) (htotal : S 0 + I 0 + R 0 = 1)
    (hgrow : (β / γ)⁻¹ < S 0) :
    ∀ t ∈ Ici (0:ℝ), S t * Real.exp (β * (∫ s in (0:ℝ)..t, I s)) = S 0 := by
  intro t ht
  obtain ⟨hInt, hEpos, hlimt, hτ0, hτd, hmono, hrange, hform, hutime, hex, hlimc⟩ :=
    peak_and_timeChange β γ S I R hsol hβ hγ hS₀ hI₀ htotal hgrow
  have hSt : S t = S 0 * Real.exp (-β * (∫ s in (0:ℝ)..t, I s)) := (hform t ht).2.2.1
  rw [hSt, mul_assoc, ← Real.exp_add]
  have h : -β * (∫ s in (0:ℝ)..t, I s) + β * (∫ s in (0:ℝ)..t, I s) = 0 := by ring
  rw [h, Real.exp_zero, mul_one]

/-- Small-seed limit along explicit sequences for `R₀ = 2`. -/
private theorem peak_limit_two (S I R : ℝ → ℝ)
    (hsol : IsSolution 2 1 1 S I R)
    (hS₀ : 0 < S 0) (hI₀ : 0 < I 0) (htotal : S 0 + I 0 + R 0 = 1)
    (hgrow : ((2:ℝ)/1)⁻¹ < S 0) :
    Tendsto (fun n : ℕ => 1/((n:ℝ)+1) + (1 - (1/4)*(1/((n:ℝ)+1)))
        - ((2:ℝ)/1)⁻¹ * (1 + Real.log (((2:ℝ)/1) * (1 - (1/4)*(1/((n:ℝ)+1))))))
      atTop (𝓝 (1 - ((2:ℝ)/1)⁻¹ * (1 + Real.log ((2:ℝ)/1)))) := by
  have hfull :=
    peak_and_timeChange 2 1 S I R hsol (by norm_num) (by norm_num) hS₀ hI₀ htotal hgrow
  obtain ⟨hInt, hEpos, hlimt, hτ0, hτd, hmono, hrange, hform, hutime, hex, hlimc⟩ := hfull
  have hpos : ∀ n : ℕ, 0 < (1:ℝ) - (1/4)*(1/((n:ℝ)+1)) ∧ 0 < (1:ℝ)/((n:ℝ)+1) ∧
      ((2:ℝ)/1)⁻¹ < 1 - (1/4)*(1/((n:ℝ)+1)) := by
    intro n
    have hn : (0:ℝ) ≤ (n:ℝ) := Nat.cast_nonneg n
    have hnp : (0:ℝ) < (n:ℝ)+1 := by linarith
    have hle : (1:ℝ)/((n:ℝ)+1) ≤ 1 := (div_le_one₀ hnp).mpr (by linarith)
    have hsmall : (1/4:ℝ)*(1/((n:ℝ)+1)) ≤ 1/4 := by
      calc (1/4:ℝ)*(1/((n:ℝ)+1)) ≤ (1/4)*1 :=
            mul_le_mul_of_nonneg_left hle (by norm_num)
        _ = 1/4 := mul_one _
    have h2 : ((2:ℝ)/1)⁻¹ = 1/2 := by norm_num
    refine ⟨by linarith, div_pos zero_lt_one hnp, by rw [h2]; linarith⟩
  have hs₀ : Tendsto (fun n : ℕ => (1:ℝ) - (1/4)*(1/((n:ℝ)+1))) atTop (𝓝 1) := by
    have h14 : Tendsto (fun n : ℕ => (1/4:ℝ)*(1/((n:ℝ)+1))) atTop (𝓝 ((1/4)*0)) :=
      tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat
    rw [mul_zero] at h14
    have h : Tendsto (fun n : ℕ => (1:ℝ) - (1/4)*(1/((n:ℝ)+1))) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub h14
    rw [sub_zero] at h
    exact h
  have hi₀ : Tendsto (fun n : ℕ => (1:ℝ)/((n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  exact hlimc _ _ hpos hs₀ hi₀

/-- Peak-height value for `R₀ = 2`, `S₀ = 3/4`, `I₀ = 1/4` (growing regime). -/
private theorem peak_value_two (S I R : ℝ → ℝ)
    (hsol : IsSolution 2 1 1 S I R)
    (hS₀ : S 0 = 3/4) (hI₀ : I 0 = 1/4) (hR₀ : R 0 = 0) :
    ∃ tp : ℝ, 0 < tp ∧ IsMaxOn I (Ici 0) tp ∧
      I tp = 1 - (1 + Real.log (3/2)) / 2 := by
  have hS₀pos : 0 < S 0 := by rw [hS₀]; norm_num
  have hI₀pos : 0 < I 0 := by rw [hI₀]; norm_num
  have htotal : S 0 + I 0 + R 0 = 1 := by rw [hS₀, hI₀, hR₀]; norm_num
  have hgrow : ((2:ℝ)/1)⁻¹ < S 0 := by rw [hS₀]; norm_num
  obtain ⟨hInt, hEpos, hlimt, hτ0, hτd, hmono, hrange, hform, hutime, hex, hlimc⟩ :=
    peak_and_timeChange 2 1 S I R hsol (by norm_num) (by norm_num)
      hS₀pos hI₀pos htotal hgrow
  obtain ⟨tp, htp_pos, hmax, hS, hI, hmem, hτ, htime, hiff⟩ := hex
  refine ⟨tp, htp_pos, hmax, ?_⟩
  have hI' : I tp = I 0 + S 0 - ((2:ℝ)/1)⁻¹ * (1 + Real.log (((2:ℝ)/1) * S 0)) := hI
  have hR : (2:ℝ)/1 = 2 := by norm_num
  rw [hI', hS₀, hI₀, hR]
  have h : (2:ℝ) * (3/4) = 3/2 := by norm_num
  have h2 : (2:ℝ)⁻¹ = 1/2 := by norm_num
  rw [h, h2]
  ring

end DomainsTest.Biology.SIRPeak
