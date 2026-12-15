/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ShapeConformationalRatio.Score

/-! # The Fisher integrand of the GEV core -/

@[expose] public section

open MeasureTheory Filter Topology Real ProbabilityTheory

noncomputable section

namespace Domains.Biology.ShapeConformationalRatio.GevCore

variable {ξ σ μ : ℝ}

/- `gc'² / gc`. -/
def R0 (ξ t : ℝ) : ℝ := gc' ξ t ^ 2 / gc ξ t

theorem R0_of_nonpos (ξ : ℝ) {t : ℝ} (ht : t ≤ 0) : R0 ξ t = 0 := by
  simp [R0, gc'_of_nonpos ξ ht]

theorem R0_pos_eq {ξ t : ℝ} (hξ : 0 < ξ) (ht : 0 < t) :
    R0 ξ t = Real.exp (-(t ^ (-(1 / ξ)))) * (t ^ (-(1 / ξ))) ^ (1 + 3 * ξ) *
      ((1 / ξ) * t ^ (-(1 / ξ)) - (1 + 1 / ξ)) ^ 2 := by
  have hs0 : 0 < t ^ (-(1 / ξ)) := Real.rpow_pos_of_pos ht _
  set s := t ^ (-(1 / ξ))
  have e1 : s ^ (2 + 2 * ξ) = s * s ^ (1 + 2 * ξ) := by
    rw [← Real.rpow_one_add' hs0.le (by linarith)]; congr 1; ring
  have e2 : s ^ (1 + 2 * ξ) * s ^ (1 + 2 * ξ) = s ^ (1 + 3 * ξ) * s ^ (1 + ξ) := by
    rw [← Real.rpow_add hs0, ← Real.rpow_add hs0]; congr 1; ring
  have hP : 0 < s ^ (1 + ξ) := Real.rpow_pos_of_pos hs0 _
  have hE := Real.exp_pos (-s)
  have hg : gc ξ t = s ^ (1 + ξ) * Real.exp (-s) := by simp [gc, ht, s]
  have hg' : gc' ξ t = Real.exp (-s) * (s ^ (1 + 2 * ξ) * (1 / ξ * s - (1 + 1 / ξ))) := by
    simp only [gc', ht, ite_true]; rw [e1]; ring
  rw [R0, hg, hg', div_eq_iff (by positivity)]
  calc _ = Real.exp (-s) ^ 2 * (s ^ (1 + 2 * ξ) * s ^ (1 + 2 * ξ)) * (1 / ξ * s - (1 + 1 / ξ)) ^ 2
      := by
        ring
    _ = _ := by rw [e2]; ring


theorem rpow_mul_exp_neg_le6 {b s : ℝ} (hb : b ≤ 6) (hb0 : 0 ≤ b) (hs : 0 < s) :
    s ^ b * Real.exp (-s) ≤ 721 := by
  have h1 : s ^ b ≤ 1 + s ^ 6 := by
    rcases le_total s 1 with h | h
    · have := Real.rpow_le_one hs.le h hb0
      nlinarith [pow_nonneg hs.le 6]
    · have := Real.rpow_le_rpow_of_exponent_le h hb
      rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at this
      linarith
  have h2 : s ^ 6 * Real.exp (-s) ≤ 720 := by
    have h := Real.pow_div_factorial_le_exp s hs.le 6
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos s)]
    norm_num [Nat.factorial] at h
    nlinarith [Real.exp_pos s]
  have h3 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-s)).le
  nlinarith

theorem R0_nonneg (ξ t : ℝ) : 0 ≤ R0 ξ t := by
  unfold R0 gc
  split_ifs
  · positivity
  · simp

theorem R0_le {ξ : ℝ} (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) (t : ℝ) :
    R0 ξ t ≤ 2 * (1 / ξ) ^ 2 * 721 + 2 * (1 + 1 / ξ) ^ 2 * 721 := by
  by_cases ht : 0 < t
  · rw [R0_pos_eq hξ ht]
    have hs0 : 0 < t ^ (-(1 / ξ)) := Real.rpow_pos_of_pos ht _
    set s := t ^ (-(1 / ξ))
    have hb1 := rpow_mul_exp_neg_le6 (b := 3 + 3 * ξ) (s := s) (by linarith) (by linarith) hs0
    have hb2 := rpow_mul_exp_neg_le6 (b := 1 + 3 * ξ) (s := s) (by linarith) (by linarith) hs0
    have e1 : s ^ (3 + 3 * ξ) = s ^ (2 : ℕ) * s ^ (1 + 3 * ξ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hs0]; congr 1; push_cast; ring
    have hK : ((1 / ξ) * s - (1 + 1 / ξ)) ^ 2 ≤ 2 * (1 / ξ) ^ 2 * s ^ 2 + 2 * (1 + 1 / ξ) ^ 2 := by
      nlinarith [sq_nonneg ((1 / ξ) * s + (1 + 1 / ξ))]
    have hp : 0 ≤ s ^ (1 + 3 * ξ) * Real.exp (-s) := by positivity
    calc Real.exp (-s) * s ^ (1 + 3 * ξ) * ((1 / ξ) * s - (1 + 1 / ξ)) ^ 2
        = (s ^ (1 + 3 * ξ) * Real.exp (-s)) * ((1 / ξ) * s - (1 + 1 / ξ)) ^ 2 := by ring
      _ ≤ (s ^ (1 + 3 * ξ) * Real.exp (-s)) *
            (2 * (1 / ξ) ^ 2 * s ^ 2 + 2 * (1 + 1 / ξ) ^ 2) := mul_le_mul_of_nonneg_left hK hp
      _ = 2 * (1 / ξ) ^ 2 * (s ^ (3 + 3 * ξ) * Real.exp (-s)) +
            2 * (1 + 1 / ξ) ^ 2 * (s ^ (1 + 3 * ξ) * Real.exp (-s)) := by rw [e1]; ring
      _ ≤ _ := by
          gcongr
  · rw [R0_of_nonpos ξ (not_lt.1 ht)]; positivity


theorem R0_tail {ξ t : ℝ} (hξ : 0 < ξ) (ht : 1 ≤ t) :
    R0 ξ t ≤ (1 + 2 * (1 / ξ)) ^ 2 * t ^ (-(1 / ξ) - 3) := by
  have ht0 : 0 < t := lt_of_lt_of_le one_pos ht
  rw [R0_pos_eq hξ ht0]
  have hs0 : 0 < t ^ (-(1 / ξ)) := Real.rpow_pos_of_pos ht0 _
  have hs1 := s_le_one hξ ht
  set s := t ^ (-(1 / ξ)) with hs
  have hpow : s ^ (1 + 3 * ξ) = t ^ (-(1 / ξ) - 3) := by
    rw [hs, ← Real.rpow_mul ht0.le]; congr 1; field_simp; ring
  have ha : (0 : ℝ) ≤ 1 / ξ := by positivity
  have hK : ((1 / ξ) * s - (1 + 1 / ξ)) ^ 2 ≤ (1 + 2 * (1 / ξ)) ^ 2 := by
    have h1 : -(1 + 2 * (1 / ξ)) ≤ (1 / ξ) * s - (1 + 1 / ξ) := by nlinarith
    have h2 : (1 / ξ) * s - (1 + 1 / ξ) ≤ 1 + 2 * (1 / ξ) := by nlinarith
    nlinarith
  have hE : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hp : 0 ≤ s ^ (1 + 3 * ξ) := by positivity
  rw [← hpow]
  calc Real.exp (-s) * s ^ (1 + 3 * ξ) * ((1 / ξ) * s - (1 + 1 / ξ)) ^ 2
      ≤ 1 * s ^ (1 + 3 * ξ) * (1 + 2 * (1 / ξ)) ^ 2 := by gcongr
    _ = _ := by ring

theorem measurable_R0 (hξ : 0 < ξ) : Measurable (R0 ξ) :=
  ((measurable_gc' hξ).pow_const 2).div (measurable_gc hξ)

theorem integrable_R0 (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) : Integrable (R0 ξ) := by
  refine integrable_of_tail (c := -(1 / ξ) - 3) (B := 2 * (1 / ξ) ^ 2 * 721 + 2 * (1 + 1 / ξ) ^ 2 *
      721)
    (K := (1 + 2 * (1 / ξ)) ^ 2) ?_ (measurable_R0 hξ).aestronglyMeasurable
    (fun t ht => R0_of_nonpos ξ ht) (fun t => ?_) (fun t ht => ?_)
  · have : 0 < 1 / ξ := one_div_pos.2 hξ
    linarith
  · rw [abs_of_nonneg (R0_nonneg ξ t)]; exact R0_le hξ hξ1 t
  · rw [abs_of_nonneg (R0_nonneg ξ t)]; exact R0_tail hξ ht

theorem integrable_sq_mul_R0 (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) : Integrable (fun t => t ^ 2 * R0 ξ t) := by
  refine integrable_of_tail (c := -(1 / ξ) - 1)
    (B := 2 * (1 / ξ) ^ 2 * 721 + 2 * (1 + 1 / ξ) ^ 2 * 721 + (1 + 2 * (1 / ξ)) ^ 2)
    (K := (1 + 2 * (1 / ξ)) ^ 2) ?_
    ((measurable_id.pow_const 2).mul (measurable_R0 hξ)).aestronglyMeasurable
    (fun t ht => by simp [R0_of_nonpos ξ ht]) (fun t => ?_) (fun t ht => ?_)
  · have : 0 < 1 / ξ := one_div_pos.2 hξ
    linarith
  · rw [abs_of_nonneg (mul_nonneg (sq_nonneg t) (R0_nonneg ξ t))]
    by_cases h1 : 1 ≤ t
    · have ht0 : 0 < t := lt_of_lt_of_le one_pos h1
      have := R0_tail hξ h1
      have e : t ^ 2 * t ^ (-(1 / ξ) - 3) = t ^ (-(1 / ξ) - 1) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add ht0]; congr 1; push_cast; ring
      have hle : t ^ (-(1 / ξ) - 1) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos h1 (by have : 0 < 1 / ξ := one_div_pos.2 hξ; linarith)
      calc t ^ 2 * R0 ξ t ≤ t ^ 2 * ((1 + 2 * (1 / ξ)) ^ 2 * t ^ (-(1 / ξ) - 3)) :=
            mul_le_mul_of_nonneg_left this (sq_nonneg t)
        _ = (1 + 2 * (1 / ξ)) ^ 2 * t ^ (-(1 / ξ) - 1) := by rw [← e]; ring
        _ ≤ (1 + 2 * (1 / ξ)) ^ 2 * 1 := by gcongr
        _ ≤ _ := by
            have := R0_le hξ hξ1 0
            have h0 := R0_nonneg ξ 0
            nlinarith
    · push Not at h1
      by_cases h0 : 0 ≤ t
      · have : t ^ 2 ≤ 1 := by nlinarith
        calc t ^ 2 * R0 ξ t ≤ 1 * R0 ξ t := mul_le_mul_of_nonneg_right this (R0_nonneg ξ t)
          _ ≤ _ := by
            have := R0_le hξ hξ1 t
            nlinarith [sq_nonneg (1 + 2 * (1 / ξ))]
      · push Not at h0
        rw [R0_of_nonpos ξ h0.le]; simp only [mul_zero, one_div, inv_pow]
        positivity
  · rw [abs_of_nonneg (mul_nonneg (sq_nonneg t) (R0_nonneg ξ t))]
    have ht0 : 0 < t := lt_of_lt_of_le one_pos ht
    have := R0_tail hξ ht
    have e : t ^ 2 * t ^ (-(1 / ξ) - 3) = t ^ (-(1 / ξ) - 1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add ht0]; congr 1; push_cast; ring
    calc t ^ 2 * R0 ξ t ≤ t ^ 2 * ((1 + 2 * (1 / ξ)) ^ 2 * t ^ (-(1 / ξ) - 3)) :=
          mul_le_mul_of_nonneg_left this (sq_nonneg t)
      _ = _ := by rw [← e]; ring


theorem gc_pos {ξ t : ℝ} (ht : 0 < t) : 0 < gc ξ t := by
  unfold gc; simp only [ht, ite_true]; positivity

theorem gc'_eq_zero_of_gc_eq_zero {ξ t : ℝ} (h : gc ξ t = 0) : gc' ξ t = 0 := by
  by_cases ht : 0 < t
  · exact absurd h (gc_pos ht).ne'
  · exact gc'_of_nonpos ξ (not_lt.1 ht)

theorem gev'_eq_zero_of_gev_eq_zero (hσ : 0 < σ) {z : ℝ} (h : gev ξ σ μ z = 0) :
    gev' ξ σ μ z = 0 := by
  unfold gev at h
  have h0 : gc ξ (ξ / σ * z + (1 - ξ * μ / σ)) = 0 := by
    rcases mul_eq_zero.1 h with h | h
    · exfalso; have : 0 < 1 / σ := one_div_pos.2 hσ; linarith
    · exact h
  unfold gev'; rw [gc'_eq_zero_of_gc_eq_zero h0]; simp

/- `gev'² / gev`. -/
def Rg (ξ σ μ z : ℝ) : ℝ := gev' ξ σ μ z ^ 2 / gev ξ σ μ z

theorem Rg_eq (ξ σ μ z : ℝ) :
    Rg ξ σ μ z = (1 / σ) * (ξ / σ) ^ 2 * R0 ξ (ξ / σ * z + (1 - ξ * μ / σ)) := by
  unfold Rg R0 gev gev'
  by_cases h : gc ξ (ξ / σ * z + (1 - ξ * μ / σ)) = 0
  · simp [h]
  · by_cases hσ : σ = 0
    · simp [hσ]
    · field_simp

theorem integrable_Rg (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) (hσ : 0 < σ) : Integrable (Rg ξ σ μ) := by
  have := (integrable_affine (integrable_R0 hξ hξ1) (by positivity : ξ / σ ≠ 0)
    (1 - ξ * μ / σ)).const_mul ((1 / σ) * (ξ / σ) ^ 2)
  refine this.congr (Eventually.of_forall fun z => ?_)
  simp only [Rg_eq]

theorem integrable_sq_mul_Rg (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) (hσ : 0 < σ) :
    Integrable (fun z => z ^ 2 * Rg ξ σ μ z) := by
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = 1 - ξ * μ / σ := ⟨_, rfl⟩
  have h1 : Integrable (fun t => (t - β) ^ 2 * R0 ξ t) := by
    have e : (fun t => (t - β) ^ 2 * R0 ξ t) =
        fun t => 2 * (t ^ 2 * R0 ξ t) + (2 * β ^ 2) * R0 ξ t - (t + β) ^ 2 * R0 ξ t := by
      funext t; ring
    refine Integrable.mono' (((integrable_sq_mul_R0 hξ hξ1).const_mul 2).add
      ((integrable_R0 hξ hξ1).const_mul (2 * β ^ 2)))
      (((measurable_id.sub_const β).pow_const 2).mul (measurable_R0 hξ)).aestronglyMeasurable
      (Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (R0_nonneg ξ t))]
    have := R0_nonneg ξ t
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (t + β)]
  have h2 := (integrable_affine h1 (by positivity : ξ / σ ≠ 0) β).const_mul
    ((1 / σ) * (ξ / σ) ^ 2 * (σ / ξ) ^ 2)
  refine h2.congr (Eventually.of_forall fun z => ?_)
  simp only [Rg_eq, ← hβ]
  have e : ξ / σ * z + β - β = ξ / σ * z := by ring
  rw [e]
  field_simp

end Domains.Biology.ShapeConformationalRatio.GevCore
