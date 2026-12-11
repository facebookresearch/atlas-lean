/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.UnitEnergyInfluenceProfiles
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} : ∃ f : BoolCube n → ℝ, (𝔼 x,f x^2)=1 ∧ ∀ i,boolInfluence f i=1/3 := by
  apply (unit_energy_influence_profiles (fun _ : Fin n => 1/3)).1.mpr
  intro i; constructor <;> norm_num
