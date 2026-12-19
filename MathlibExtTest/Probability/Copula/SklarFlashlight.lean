/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Copula.SklarFlashlight
import Mathlib.MeasureTheory.Constructions.Pi

/-! # Reflection of a singular copula and comparison with independent uniforms -/

open MeasureTheory Set MathlibExt.Probability MathlibExt.Probability.CopulaLaw
open scoped unitInterval

private noncomputable def half : I := ⟨1 / 2, by constructor <;> norm_num⟩

private noncomputable def diagonalLaw : CopulaLaw Bool where
  law := volume.map (fun u : I => fun _ : Bool => u)
  probability := inferInstance
  uniform i := MeasurePreserving.map_of_comp (MeasurePreserving.id volume) (measurable_pi_apply i)
    (by fun_prop)

private theorem diagonal_cdf_half : diagonalLaw.cdf (fun _ => half) = 1 / 2 := by
  change (volume.map (fun u : I => fun _ : Bool => u)).real (Iic (fun _ => half)) = _
  rw [map_measureReal_apply (by fun_prop) measurableSet_Iic]
  have h : (fun u : I => fun _ : Bool => u) ⁻¹' Iic (fun _ => half) = Iic half := by
    ext u
    exact ⟨fun h => h true, fun h _ => h⟩
  rw [h, measureReal_def, unitInterval.volume_Iic, ENNReal.toReal_ofReal half.2.1]
  rfl

-- Reflecting just one channel changes the diagonal to the antidiagonal.
example (z : Bool → I) : reflect {true} z false = z false ∧
    (reflect {true} z true : ℝ) = 1 - z true := by simp [reflect, unitInterval.coe_symm_eq]

example : (diagonalLaw.flashlight {false}).flashlight {false} = diagonalLaw :=
  flashlight_involution _ _

-- In the same low/high quadrant (U, 1-U) has mass 1/2, but independent uniforms have mass 1/4.
example : (diagonalLaw.flashlight {true}).law.real (mixedOrthant {true} (fun _ => half)) = 1 / 2 ∧
    (Measure.pi (fun _ : Bool => (volume : Measure I))).real
      (mixedOrthant {true} (fun _ => half)) = 1 / 4 := by
  constructor
  · rw [flashlight_mixedOrthant]
    exact diagonal_cdf_half
  · rw [measureReal_def, mixedOrthant, Measure.pi_pi, Fintype.prod_bool]
    simp [unitInterval.volume_Ici, unitInterval.volume_Iic, unitInterval.coe_symm_eq, half]
    norm_num
