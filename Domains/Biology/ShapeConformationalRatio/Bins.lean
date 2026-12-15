/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ShapeConformationalRatio.Fisher

/-! # Binned bounds on `∫ g² / f` -/

@[expose] public section

open MeasureTheory Filter Topology Real ProbabilityTheory

noncomputable section

namespace Domains.Biology.ShapeConformationalRatio.Bins

open Domains.Biology.ShapeConformationalRatio.GevCore

variable {f g : ℝ → ℝ} {a b : ℝ}

theorem g_eq_mul (hz : ∀ x, f x = 0 → g x = 0) (x : ℝ) : g x = f x * (g x / f x) := by
  by_cases h : f x = 0
  · simp [h, hz x h]
  · field_simp

theorem sq_div_eq (x : ℝ) : g x ^ 2 / f x = f x * (g x / f x) ^ 2 := by
  by_cases h : f x = 0
  · simp [h]
  · field_simp

/- Cauchy–Schwarz on a bin. -/
theorem bin_lower (hf0 : ∀ x, 0 ≤ f x) (hfm : Measurable f) (hgm : Measurable g)
    (hz : ∀ x, f x = 0 → g x = 0) (hfi : IntegrableOn f (Set.Icc a b))
    (hgi : IntegrableOn g (Set.Icc a b)) (hFi : IntegrableOn (fun x => g x ^ 2 / f x) (Set.Icc a
        b)) :
    (∫ x in Set.Icc a b, g x) ^ 2 / (∫ x in Set.Icc a b, f x) ≤
      ∫ x in Set.Icc a b, g x ^ 2 / f x := by
  set K := Set.Icc a b with hK
  have hKm : MeasurableSet K := measurableSet_Icc
  have h := cs_lintegral (u := K.indicator f) (v := K.indicator g)
    (r := fun x => g x / f x)
    (fun s => by by_cases hs : s ∈ K <;> simp [Set.indicator, hs, hf0 s])
    ((integrable_indicator_iff hKm).2 hfi) ((integrable_indicator_iff hKm).2 hgi)
    (hgm.div hfm)
    (fun s => by
      by_cases hs : s ∈ K
      · simp only [Set.indicator, hs, ite_true]; exact g_eq_mul hz s
      · simp [Set.indicator, hs])
  rw [integral_indicator hKm, integral_indicator hKm] at h
  have e : ∀ s, K.indicator f s * (g s / f s) ^ 2 = K.indicator (fun x => g x ^ 2 / f x) s := by
    intro s
    by_cases hs : s ∈ K
    · simp only [Set.indicator, hs, ite_true]; rw [sq_div_eq s]
    · simp [Set.indicator, hs]
  simp_rw [e] at h
  have hnn : 0 ≤ᵐ[volume] K.indicator (fun x => g x ^ 2 / f x) :=
    Eventually.of_forall fun s => by
      by_cases hs : s ∈ K
      · simp only [Set.indicator, hs, ite_true]; exact div_nonneg (sq_nonneg _) (hf0 s)
      · simp [Set.indicator, hs]
  rw [← ofReal_integral_eq_lintegral_ofReal ((integrable_indicator_iff hKm).2 hFi) hnn,
    integral_indicator hKm] at h
  exact (ENNReal.ofReal_le_ofReal_iff (setIntegral_nonneg hKm fun x _ =>
    div_nonneg (sq_nonneg _) (hf0 x))).1 h


/- Upper bound on a bin from the oscillation of the score. -/
theorem bin_upper (hf0 : ∀ x, 0 ≤ f x) (hz : ∀ x, f x = 0 → g x = 0)
    (hfi : IntegrableOn f (Set.Icc a b)) (hgi : IntegrableOn g (Set.Icc a b))
    (hFi : IntegrableOn (fun x => g x ^ 2 / f x) (Set.Icc a b)) {ρ : ℝ} (_hρ : 0 ≤ ρ)
    (hosc : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |g x / f x - g y / f y| ≤ ρ)
    (hM : 0 < ∫ x in Set.Icc a b, f x) :
    ∫ x in Set.Icc a b, g x ^ 2 / f x ≤
      (∫ x in Set.Icc a b, g x) ^ 2 / (∫ x in Set.Icc a b, f x) +
        (∫ x in Set.Icc a b, f x) * ρ ^ 2 := by
  set K := Set.Icc a b with hK
  have hKm : MeasurableSet K := measurableSet_Icc
  set M := ∫ x in K, f x with hMdef
  set D := ∫ x in K, g x with hDdef
  set r : ℝ → ℝ := fun x => g x / f x with hr
  have hgr : ∀ x, g x = f x * r x := fun x => g_eq_mul hz x
  have hF : ∀ x, g x ^ 2 / f x = f x * r x ^ 2 := fun x => sq_div_eq x
  have hD : D = ∫ x in K, f x * r x := by
    rw [hDdef]; congr 1; funext x; exact hgr x
  set c := D / M with hc
  -- pointwise bound on `r - c`
  have hrc : ∀ x ∈ K, |r x - c| ≤ ρ := by
    intro x hx
    have h1 : IntegrableOn (fun y => f y * (r x - r y)) K := by
      have : IntegrableOn (fun y => r x * f y - g y) K := (hfi.const_mul (r x)).sub hgi
      refine this.congr_fun (fun y _ => ?_) hKm
      simp only; rw [hgr y]; ring
    have e : M * (r x - c) = ∫ y in K, f y * (r x - r y) := by
      have : ∫ y in K, f y * (r x - r y) = r x * M - D := by
        have h2 : ∫ y in K, f y * (r x - r y) = ∫ y in K, (r x * f y - g y) := by
          congr 1; funext y; rw [hgr y]; ring
        rw [h2, integral_sub (hfi.const_mul (r x)) hgi, integral_const_mul]
      rw [this, hc]; field_simp
    have hb : |∫ y in K, f y * (r x - r y)| ≤ M * ρ := by
      calc |∫ y in K, f y * (r x - r y)| ≤ ∫ y in K, |f y * (r x - r y)| := by
            have := norm_integral_le_integral_norm (μ := volume.restrict K)
              (fun y => f y * (r x - r y))
            simpa using this
        _ ≤ ∫ y in K, f y * ρ := by
            refine setIntegral_mono_on h1.abs (hfi.mul_const ρ) hKm fun y hy => ?_
            rw [abs_mul, abs_of_nonneg (hf0 y)]
            exact mul_le_mul_of_nonneg_left (hosc x hx y hy) (hf0 y)
        _ = M * ρ := by rw [integral_mul_const]
    rw [← e, abs_mul, abs_of_pos hM] at hb
    exact le_of_mul_le_mul_left hb hM
  -- the variance decomposition
  have hI1 : IntegrableOn (fun x => f x * r x) K := hgi.congr_fun (fun x _ => hgr x) hKm
  have hI2 : IntegrableOn (fun x => f x * r x ^ 2) K := hFi.congr_fun (fun x _ => hF x) hKm
  have hdec : ∫ x in K, f x * r x ^ 2 =
      (∫ x in K, f x * (r x - c) ^ 2) + 2 * c * D - c ^ 2 * M := by
    have e : ∀ x, f x * (r x - c) ^ 2 = f x * r x ^ 2 - 2 * c * (f x * r x) + c ^ 2 * f x :=
      fun x => by ring
    simp_rw [e]
    have h12 : IntegrableOn (fun x => f x * r x ^ 2 - 2 * c * (f x * r x)) K :=
      hI2.sub (hI1.const_mul (2 * c))
    have h3 : IntegrableOn (fun x => c ^ 2 * f x) K := hfi.const_mul _
    have h4 : IntegrableOn (fun x => 2 * c * (f x * r x)) K := hI1.const_mul _
    rw [integral_add h12 h3, integral_sub hI2 h4, integral_const_mul, integral_const_mul, ← hD]
    ring
  have hle : ∫ x in K, f x * (r x - c) ^ 2 ≤ M * ρ ^ 2 := by
    calc ∫ x in K, f x * (r x - c) ^ 2 ≤ ∫ x in K, f x * ρ ^ 2 := by
          have hi : IntegrableOn (fun x => f x * (r x - c) ^ 2) K := by
            have e : ∀ x, f x * (r x - c) ^ 2 =
                f x * r x ^ 2 - 2 * c * (f x * r x) + c ^ 2 * f x := fun x => by ring
            simp_rw [e]
            have h12 : IntegrableOn (fun x => f x * r x ^ 2 - 2 * c * (f x * r x)) K :=
              hI2.sub (hI1.const_mul (2 * c))
            exact h12.add (hfi.const_mul (c ^ 2))
          refine setIntegral_mono_on hi (hfi.mul_const _) hKm fun x hx => ?_
          have := hrc x hx
          have h2 : (r x - c) ^ 2 ≤ ρ ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
          exact mul_le_mul_of_nonneg_left h2 (hf0 x)
      _ = M * ρ ^ 2 := by rw [integral_mul_const]
  have : ∫ x in K, g x ^ 2 / f x = ∫ x in K, f x * r x ^ 2 := by
    congr 1; funext x; exact hF x
  rw [this, hdec]
  have e2 : 2 * c * D - c ^ 2 * M = D ^ 2 / M := by rw [hc]; field_simp; ring
  linarith

end Domains.Biology.ShapeConformationalRatio.Bins
