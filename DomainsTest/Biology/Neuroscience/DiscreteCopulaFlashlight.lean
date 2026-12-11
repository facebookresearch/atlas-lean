/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Neuroscience.DiscreteCopulaFlashlight

/-! # Discrete and reflected copulas on the diagonal -/

open MeasureTheory Set SpikeCount SpikeCount.CopulaLaw
open scoped unitInterval

private def half : I := ⟨1 / 2, by constructor <;> norm_num⟩

-- The equal-weight law supported on zero and one.
private def twoCounts : CountMargin where
  value n := if n = 0 then half else 1
  mono := by
    intro a b hab
    by_cases hb : b = 0
    · subst b; obtain rfl := Nat.eq_zero_of_le_zero hab; exact le_rfl
    · simp only [hb, ↓reduceIte]; exact unitInterval.le_one'
  cofinal u _ := ⟨1, unitInterval.le_one'⟩

private noncomputable def diagonal : CopulaLaw Bool where
  law := volume.map (fun u : I => fun _ : Bool => u)
  probability := (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  uniform i := MeasurePreserving.map_of_comp (MeasurePreserving.id volume) (measurable_pi_apply i)
    (by fun_prop)

-- Perfect dependence: the joint zero-count CDF is one half, not one quarter.
private theorem joint_zero : (diagonal.countPMF (fun _ => twoCounts)).toMeasure.real (Iic (fun _ => 0)) = 1 / 2 := by
  rw [countPMF_cdf]
  change (volume.map (fun u : I => fun _ : Bool => u)).real (Iic (fun _ => half)) = _
  rw [map_measureReal_apply (by fun_prop) (by exact measurableSet_Iic)]
  have h : (fun u : I => fun _ : Bool => u) ⁻¹' Iic (fun _ => half) = Iic half := by
    ext u
    exact ⟨fun h => h true, fun h _ => h⟩
  rw [h, measureReal_def, unitInterval.volume_Iic, ENNReal.toReal_ofReal half.2.1]
  rfl

-- The unbounded count vector space includes an atom at the all-zero vector.
example : ((diagonal.countPMF (fun _ => twoCounts)) (fun _ => 0)).toReal = 1 / 2 := by
  have h : Iic (fun _ : Bool => (0 : ℕ)) = {fun _ => 0} := by
    ext n
    constructor
    · intro hn
      exact funext fun i => Nat.eq_zero_of_le_zero (hn i)
    · rintro rfl
      exact le_rfl
  simpa only [h, measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    using joint_zero

-- The left face before observing count zero is zero, not the CDF at zero.
example : twoCounts.lower 0 = 0 ∧ twoCounts.value 0 = half ∧ twoCounts.lower 1 = half := by
  exact ⟨rfl, rfl, rfl⟩

-- Reflecting just one channel changes the diagonal to the antidiagonal.
example (z : Bool → I) : reflect {true} z false = z false ∧
    (reflect {true} z true : ℝ) = 1 - z true := by simp [reflect, unitInterval.coe_symm_eq]

example : (diagonal.flashlight {false}).flashlight {false} = diagonal :=
  flashlight_involution _ _
