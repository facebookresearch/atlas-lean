/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Neuroscience.DiscreteCopulaFlashlight
import Mathlib.MeasureTheory.Constructions.Pi

/-! # Discrete and reflected copulas on the diagonal -/

open MeasureTheory Set SpikeCount SpikeCount.CopulaLaw
open scoped unitInterval

private noncomputable def half : I := ⟨1 / 2, by constructor <;> norm_num⟩

-- The equal-weight law supported on zero and one.
private noncomputable def twoCounts : CountMargin where
  value n := if n = 0 then half else 1
  mono := by
    intro a b hab
    by_cases hb : b = 0
    · subst b; obtain rfl := Nat.eq_zero_of_le_zero hab; exact le_rfl
    · simp only [hb, ↓reduceIte]; exact unitInterval.le_one'
  cofinal _ _ := ⟨1, unitInterval.le_one'⟩

private noncomputable def diagonalLaw : CopulaLaw Bool where
  law := volume.map (fun u : I => fun _ : Bool => u)
  probability := inferInstance
  uniform i := MeasurePreserving.map_of_comp (MeasurePreserving.id volume) (measurable_pi_apply i)
    (by fun_prop)

-- Perfect dependence: the joint zero-count CDF is one half, not one quarter.
private theorem joint_zero :
    (diagonalLaw.countPMF (fun _ => twoCounts)).toMeasure.real (Iic (fun _ => 0)) = 1 / 2 := by
  rw [countPMF_cdf]
  change (volume.map (fun u : I => fun _ : Bool => u)).real (Iic (fun _ => half)) = _
  rw [map_measureReal_apply (by fun_prop) measurableSet_Iic]
  have h : (fun u : I => fun _ : Bool => u) ⁻¹' Iic (fun _ => half) = Iic half := by
    ext u
    exact ⟨fun h => h true, fun h _ => h⟩
  rw [h, measureReal_def, unitInterval.volume_Iic, ENNReal.toReal_ofReal half.2.1]
  rfl

-- The unbounded count vector space includes an atom at the all-zero vector.
example : ((diagonalLaw.countPMF (fun _ => twoCounts)) (fun _ => 0)).toReal = 1 / 2 := by
  have h : Iic (fun _ : Bool => (0 : ℕ)) = {fun _ => 0} := by
    ext n
    constructor
    · intro hn
      exact funext fun i => Nat.eq_zero_of_le_zero (hn i)
    · rintro rfl
      exact fun _ => Nat.zero_le 0
  simpa only [h, measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    using joint_zero

-- The left face before observing count zero is zero, not the CDF at zero.
example : twoCounts.lower 0 = 0 ∧ twoCounts.value 0 = half ∧ twoCounts.lower 1 = half := by
  exact ⟨rfl, rfl, rfl⟩

-- Reflecting just one channel changes the diagonal to the antidiagonal.
example (z : Bool → I) : reflect {true} z false = z false ∧
    (reflect {true} z true : ℝ) = 1 - z true := by simp [reflect, unitInterval.coe_symm_eq]

-- A single reflection eliminates the joint low-count atom of the diagonal model.
example : ((diagonalLaw.flashlight {true}).countPMF (fun _ => twoCounts)).toMeasure.real
    (Iic (fun _ => 0)) = 0 := by
  rw [countPMF_cdf]
  let f := reflect ({true} : Finset Bool)
  let d := fun u : I => fun _ : Bool => u
  change ((volume.map d).map f).real (Iic (fun _ => half)) = 0
  have hd : Measurable d := Measurable.of_eval fun _ => measurable_id
  have hf : Measurable f := measurable_reflect _
  rw [map_measureReal_apply hf measurableSet_Iic, map_measureReal_apply hd (hf measurableSet_Iic)]
  have h : d ⁻¹' (f ⁻¹' Iic (fun _ => half)) = {half} := by
    ext t
    change (∀ i, reflect {true} (d t) i ≤ half) ↔ t = half
    have hs : unitInterval.symm half = half := by
      apply Subtype.ext
      norm_num [unitInterval.coe_symm_eq, half]
    constructor
    · intro ht
      apply le_antisymm
      · simpa [reflect, d] using ht false
      · have hσ : unitInterval.symm t ≤ half := by simpa [reflect, d] using ht true
        simpa only [hs] using unitInterval.symm_le_comm.1 hσ
    · rintro rfl i
      cases i <;> simp [reflect, d, hs]
  simp [h, measureReal_def]

example : (diagonalLaw.flashlight {false}).flashlight {false} = diagonalLaw :=
  flashlight_involution _ _

-- In the same low/high quadrant (U, 1-U) has mass 1/2, but independent uniforms have mass 1/4.
example : (diagonalLaw.flashlight {true}).law.real (mixedOrthant {true} (fun _ => half)) = 1 / 2 ∧
    (Measure.pi (fun _ : Bool => (volume : Measure I))).real
      (mixedOrthant {true} (fun _ => half)) = 1 / 4 := by
  constructor
  · rw [flashlight_mixedOrthant]
    simpa only [countPMF_cdf, show twoCounts.value 0 = half from rfl] using joint_zero
  · rw [measureReal_def, mixedOrthant, Measure.pi_pi, Fintype.prod_bool]
    simp [unitInterval.volume_Ici, unitInterval.volume_Iic, unitInterval.coe_symm_eq, half] <;>
      norm_num
