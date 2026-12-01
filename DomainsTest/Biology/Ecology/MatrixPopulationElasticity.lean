/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.MatrixPopulationElasticity
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

namespace Domains.Biology.Ecology.MatrixPopulationElasticity

open Matrix

private def projection : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 2
private def stableStage : Fin 1 → ℝ := fun _ ↦ 3
private def reproductiveValue : Fin 1 → ℝ := fun _ ↦ 2

local notation "A" => Matrix.of projection
local notation "w" => stableStage
local notation "v" => reproductiveValue

-- Evaluate the projection, dot product and elasticity without the general theorem.
private theorem rightEigenvector : A *ᵥ w = (2 : ℝ) • w := by
  funext i
  norm_num [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_one, projection, stableStage]

private theorem leftEigenvector : v ᵥ* A = (2 : ℝ) • v := by
  funext i
  norm_num [Matrix.vecMul_apply_eq_sum, Fin.sum_univ_one, projection, reproductiveValue]

example : v ⬝ᵥ w = 6 := by
  norm_num [dotProduct, Fin.sum_univ_one, reproductiveValue, stableStage]

example : (∑ i, ∑ j, projection i j / (2 : ℝ) * (v i * w j / (v ⬝ᵥ w))) = 1 := by
  norm_num [dotProduct, Fin.sum_univ_one, projection, reproductiveValue, stableStage]

-- The same matrix has strictly positive entries already at power one.
example : (∑ i, ∑ j, projection i j / (2 : ℝ) * (v i * w j / (v ⬝ᵥ w))) = 1 := by
  refine sum_elasticities (by decide) projection (fun i j ↦ by norm_num [projection])
    ⟨1, by decide, fun i j ↦ by norm_num [projection]⟩ 2 w v
    (fun i ↦ by norm_num [stableStage]) (fun i ↦ by norm_num [reproductiveValue])
    rightEigenvector leftEigenvector

end Domains.Biology.Ecology.MatrixPopulationElasticity
