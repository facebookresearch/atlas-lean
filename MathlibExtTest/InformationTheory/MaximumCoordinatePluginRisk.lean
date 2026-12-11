/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.MaximumCoordinatePluginRisk
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.NormNum

open MeasureTheory ProbabilityTheory
open scoped BigOperators

example (θ : Fin 2 → ℝ) :
    let P := Measure.pi fun _ : Fin 2 => gaussianReal 0 1
    (∫ x : Fin 2 → ℝ, ((⨆ i, θ i + x i) - (⨆ i, θ i)) ^ 2 ∂P) ≤
      Real.log 4 / (3 / 8 : ℝ) := by
  intro P
  have hlaw (i : Fin 2) : HasLaw (fun x : Fin 2 → ℝ => x i) (gaussianReal 0 1) P :=
    (measurePreserving_eval (fun _ : Fin 2 => gaussianReal 0 1) i).hasLaw
  have h := InformationTheory.maximum_coordinate_plugin_risk θ
    (fun (i : Fin 2) (x : Fin 2 → ℝ) => x i) hlaw (3 / 8) (by norm_num) (by norm_num)
  have hs : Real.sqrt (1 - 2 * (3 / 8 : ℝ)) = 1 / 2 := by
    rw [show 1 - 2 * (3 / 8 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hc : (Fintype.card (Fin 2) : ℝ) *
      (Real.sqrt (1 - 2 * (3 / 8 : ℝ)))⁻¹ = 4 := by
    rw [hs]
    norm_num
  simpa only [hc] using h.2
