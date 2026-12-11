/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.ImperfectTestingQuarantine
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Tests of imperfect testing and quarantine

These examples apply `WantedExt.Biology.ImperfectTestingQuarantineWanted.diagnostic_test_model`
with positive rates and imperfect tests, including balanced and unbalanced susceptible flows,
conservation, infected Jacobians, and monotonicity. They also cover zero transmission and testing.
-/

namespace DomainsTest.Biology.Epidemiology.ImperfectTestingQuarantine

open WantedExt.Biology.ImperfectTestingQuarantineWanted
open Matrix

private noncomputable def parameters : Parameters where
  N := 100
  β := 3
  γ := 1
  α := 1 / 4
  ρ := 2
  φ := 2
  σA := 1 / 2
  τA := 3 / 4
  σB := 3 / 4
  τB := 1 / 2

private theorem model : type_of% (diagnostic_test_model parameters
    (by norm_num [parameters]) (by norm_num [parameters]) (by norm_num [parameters])
    (by norm_num [parameters]) (by norm_num [parameters]) (by norm_num [parameters])
    (by norm_num [parameters]) (by norm_num [parameters]) (by norm_num [parameters])
    (by norm_num [parameters])) :=
  diagnostic_test_model parameters
    (by norm_num [parameters]) (by norm_num [parameters]) (by norm_num [parameters])
    (by norm_num [parameters]) (by norm_num [parameters]) (by norm_num [parameters])
    (by norm_num [parameters]) (by norm_num [parameters]) (by norm_num [parameters])
    (by norm_num [parameters])

example : totalPopulation (vectorField parameters ![60, 10, 5, 2, 20, 3]) = 0 ∧
    ![vectorField parameters ![60, 10, 5, 2, 20, 3] 2,
      vectorField parameters ![60, 10, 5, 2, 20, 3] 3] =
      newInfections parameters ![60, 10, 5, 2, 20, 3] -
        infectionTransfers parameters ![60, 10, 5, 2, 20, 3] :=
  model.1 _ (by norm_num [mixingPopulation, parameters])

example (x : ℝ → Fin 6 → ℝ)
    (hpos : ∀ t ∈ Set.uIcc (0 : ℝ) 2, 0 < mixingPopulation parameters (x t))
    (hx : ∀ t ∈ Set.uIcc (0 : ℝ) 2,
      HasDerivWithinAt x (vectorField parameters (x t)) (Set.uIcc 0 2) t) :
    totalPopulation (x 0) = totalPopulation (x 2) :=
  model.2.1 0 2 x hpos hx 0 (by norm_num) 2 (by norm_num)

example : mixingPopulation parameters ![60, 10, 5, 2, 20, 3] = 85 := by
  have h := model.2.2.1 ![60, 10, 5, 2, 20, 3] (by norm_num [totalPopulation, parameters])
  norm_num at h
  exact h

example : vectorField parameters ![100, 0, 0, 0, 0, 0] ≠ 0 := by
  intro h
  have hb := model.2.2.2.1.mp h
  norm_num [parameters] at hb

example : vectorField parameters ![200 / 3, 100 / 3, 0, 0, 0, 0] = 0 := by
  apply (model.2.2.2.2.1 (200 / 3) (100 / 3)
    (by norm_num) (by norm_num) (by norm_num [parameters])).1.mpr
  norm_num [parameters]

example : vectorField parameters ![80, 20, 0, 0, 0, 0] ≠ 0 := by
  intro h
  have hb := (model.2.2.2.2.1 80 20
    (by norm_num) (by norm_num) (by norm_num [parameters])).1.mp h
  norm_num [parameters] at hb

example :
    let x₀ : Fin 6 → ℝ := ![200 / 3, 100 / 3, 0, 0, 0, 0]
    let F := infectionMatrix parameters x₀
    let V := transferMatrix parameters x₀
    0 < mixingPopulation parameters x₀ ∧
    HasFDerivAt (fun z => newInfections parameters (infectedSlice x₀ z))
      (LinearMap.toContinuousLinearMap (Matrix.toLin' F)) 0 ∧
    HasFDerivAt (fun z => infectionTransfers parameters (infectedSlice x₀ z))
      (LinearMap.toContinuousLinearMap (Matrix.toLin' V)) 0 ∧
    F = !![3, 0; 0, 0] ∧ V = !![2, 0; -1, 1] ∧
    0 < V 0 0 ∧ 0 < V 1 1 ∧ IsUnit V ∧
    F * V⁻¹ = !![3 / 2, 0; 0, 0] ∧
    MathlibExt.Biology.Epidemiology.NextGenerationMatrix.R0 F V = 3 / 2 := by
  have h := (model.2.2.2.2.1 (200 / 3) (100 / 3)
    (by norm_num) (by norm_num) (by norm_num [parameters])).2 (by norm_num [parameters])
  norm_num [parameters] at h ⊢
  exact h

example : (3 : ℝ) / (1 + 4 * (1 / 2)) ≤ 3 / (1 + 2 * (1 / 2)) := by
  have h := model.2.2.2.2.2.1 (by norm_num : (2 : ℝ) ∈ Set.Ici 0)
    (by norm_num : (4 : ℝ) ∈ Set.Ici 0) (by norm_num : (2 : ℝ) ≤ 4)
  simpa [parameters] using h

example : (3 : ℝ) / (1 + 2 * (3 / 4)) ≤ 3 / (1 + 2 * (1 / 2)) := by
  have h := model.2.2.2.2.2.2 (by norm_num : (1 / 2 : ℝ) ∈ Set.Icc 0 1)
    (by norm_num : (3 / 4 : ℝ) ∈ Set.Icc 0 1) (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4)
  simpa [parameters] using h

example : AntitoneOn (fun ρ : ℝ => 0 / (1 + ρ * (1 / 2))) (Set.Ici 0) := by
  have h := diagnostic_test_model { parameters with β := 0 }
    (by norm_num [parameters]) (by norm_num) (by norm_num [parameters])
    (by norm_num [parameters]) (by norm_num [parameters]) (by norm_num [parameters])
    (by norm_num [parameters]) (by norm_num [parameters]) (by norm_num [parameters])
    (by norm_num [parameters])
  simpa [parameters] using h.2.2.2.2.2.1

example : vectorField { parameters with ρ := 0 } ![100, 0, 0, 0, 0, 0] = 0 := by
  have h := diagnostic_test_model { parameters with ρ := 0 }
    (by norm_num [parameters]) (by norm_num [parameters]) (by norm_num [parameters])
    (by norm_num [parameters]) (by norm_num) (by norm_num [parameters])
    (by norm_num [parameters]) (by norm_num [parameters]) (by norm_num [parameters])
    (by norm_num [parameters])
  exact h.2.2.2.1.mpr (by norm_num)

end DomainsTest.Biology.Epidemiology.ImperfectTestingQuarantine
