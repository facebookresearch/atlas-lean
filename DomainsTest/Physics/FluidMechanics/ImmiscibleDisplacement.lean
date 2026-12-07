/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Physics.FluidMechanics.ImmiscibleDisplacement
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Immiscible displacement checks

Compute the fractional-flow values and the two terms of the saturation equation independently,
then apply the public theorem to the same traveling saturation profile.
-/

open Engineering.Resource.ImmiscibleDisplacement (immiscible_displacement_and_fractional_flow)
open Set

-- Water immobile, oil immobile, and both mobilities positive, respectively.
example : (0 : ℝ) / (0 + 2) = 0 ∧ (2 : ℝ) / (2 + 0) = 1 ∧ (2 : ℝ) / (2 + 4) = 1 / 3 := by
  norm_num

-- A positive total does not imply either bound for signed mobilities.
example : 0 < (-1 : ℝ) + 2 ∧ (-1 : ℝ) / (-1 + 2) < 0 ∧
    0 < (2 : ℝ) + (-1) ∧ 1 < (2 : ℝ) / (2 + (-1)) := by
  norm_num

private noncomputable def saturation (t x : ℝ) : ℝ := (1 + x - 2 * t) / 2

private noncomputable def waterMobility (s : ℝ) : ℝ := 2 * s

private noncomputable def oilMobility (s : ℝ) : ℝ := 2 * (1 - s)

private noncomputable def fraction (s : ℝ) : ℝ :=
  waterMobility s / (waterMobility s + oilMobility s)

private lemma mobility_sum (s : ℝ) : waterMobility s + oilMobility s = 2 := by
  unfold waterMobility oilMobility
  ring

private lemma saturation_time (x : ℝ) : HasDerivAt (fun t ↦ saturation t x) (-1) 0 := by
  have h := (HasDerivAt.const_sub (1 + x) ((hasDerivAt_id (0 : ℝ)).const_mul 2)).mul_const (2 : ℝ)⁻¹
  simpa [saturation, div_eq_mul_inv] using h

private lemma spatial_flux (x : ℝ) : HasDerivAt (fun y ↦ 6 * saturation 0 y) 3 x := by
  have h := ((HasDerivAt.const_add 1 (hasDerivAt_id x)).mul_const (2 : ℝ)⁻¹).const_mul 6
  simpa [saturation, div_eq_mul_inv, show (6 : ℝ) * 2⁻¹ = 3 by norm_num] using h

private lemma water_flux (y : ℝ) : waterMobility (saturation 0 y) * 3 = 6 * saturation 0 y := by
  unfold waterMobility
  ring

private lemma fractional_flux (y : ℝ) : 6 * fraction (saturation 0 y) = 6 * saturation 0 y := by
  rw [fraction, mobility_sum, waterMobility, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]

-- Independent local check: q = 6, φ = 3, and S moves to the right with speed 2.
-- At the origin the water flux is 3; the time and space terms are -3 and 3.
example : waterMobility (saturation 0 0) * 3 = 6 * fraction (saturation 0 0) ∧
    6 * fraction (saturation 0 0) = 3 ∧
    3 * deriv (fun t ↦ saturation t 0) 0 = -3 ∧
    deriv (fun x ↦ 6 * fraction (saturation 0 x)) 0 = 3 := by
  rw [water_flux, fractional_flux, (saturation_time 0).deriv]
  have h : HasDerivAt (fun x ↦ 6 * fraction (saturation 0 x)) 3 0 :=
    (spatial_flux 0).congr_of_eventuallyEq (Filter.Eventually.of_forall fractional_flux)
  rw [h.deriv]
  norm_num [saturation]

-- Public API client on the same slice, with S in [0, 1] on the interval (-1, 1).
example : (∀ s ∈ Icc (0 : ℝ) 1, fraction s ∈ Icc 0 1) ∧
    ∀ x ∈ Ioo (-1 : ℝ) 1,
      waterMobility (saturation 0 x) * 3 = 6 * fraction (saturation 0 x) ∧
      3 * deriv (fun t ↦ saturation t x) 0 + deriv (fun y ↦ 6 * fraction (saturation 0 y)) x = 0 := by
  have h := immiscible_displacement_and_fractional_flow (mobW := waterMobility) (mobO := oilMobility)
    (Swc := 0) (Sor := 0) (fun s _ ↦ by rw [mobility_sum]; norm_num)
  constructor
  · intro s hs
    apply (h.1 s (by simpa using hs)).2
    rcases hs with ⟨hs0, hs1⟩
    exact ⟨mul_nonneg (by norm_num) hs0, mul_nonneg (by norm_num) (sub_nonneg.mpr hs1)⟩
  · have hSat (x : ℝ) (hx : x ∈ Ioo (-1 : ℝ) 1) : saturation 0 x ∈ Icc (0 : ℝ) (1 - 0) := by
      rcases hx with ⟨hl, hr⟩
      unfold saturation
      constructor <;> linarith
    have hTotal (x : ℝ) (_hx : x ∈ Ioo (-1 : ℝ) 1) :
        waterMobility (saturation 0 x) * 3 + oilMobility (saturation 0 x) * 3 = 6 := by
      rw [← add_mul, mobility_sum]
      norm_num
    have hBalance (x : ℝ) (_hx : x ∈ Ioo (-1 : ℝ) 1) : ∃ r : ℝ,
        HasDerivAt (fun t ↦ 3 * saturation t x) r 0 ∧
        HasDerivAt (fun y ↦ waterMobility (saturation 0 y) * 3) (-r) x := by
      refine ⟨-3, ?_, ?_⟩
      · simpa using (saturation_time x).const_mul 3
      · simpa using (spatial_flux x).congr_of_eventuallyEq (Filter.Eventually.of_forall water_flux)
    intro x hx
    have hResult := h.2 (drive := fun _ _ ↦ 3) (by norm_num) hSat hTotal hBalance x hx
    refine ⟨hResult.1, ?_⟩
    have hpde : HasDerivAt (fun y ↦ 6 * fraction (saturation 0 y))
        (-(3 * deriv (fun t ↦ saturation t x) 0)) x := hResult.2
    rw [hpde.deriv, add_neg_cancel]

-- Zero total flux needs no nonzero-rate hypothesis, even for symbolic saturation and time.
example (s t : ℝ) (hs : s ∈ Icc (0 : ℝ) (1 - 0)) :
    ∀ x ∈ Ioo (-1 : ℝ) 1,
      waterMobility s * 0 = 0 * fraction s ∧
      HasDerivAt (fun _ : ℝ ↦ 0 * fraction s) 0 x := by
  have h := immiscible_displacement_and_fractional_flow
    (mobW := waterMobility) (mobO := oilMobility) (Swc := 0) (Sor := 0)
    (fun a _ ↦ by rw [mobility_sum]; norm_num)
  intro x hx
  have hResult := h.2 (t := t) (φ := 3) (q := 0) (S := fun _ _ ↦ s) (drive := fun _ _ ↦ 0)
    (by norm_num) (fun _ _ ↦ hs) (by intros; simp only [mul_zero, add_zero])
    (fun y _ ↦ ⟨0, hasDerivAt_const t (3 * s), by
      simpa only [neg_zero] using hasDerivAt_const y (waterMobility s * 0)⟩) x hx
  refine ⟨hResult.1, ?_⟩
  simpa only [fraction, (hasDerivAt_const t s).deriv, mul_zero, neg_zero] using hResult.2
