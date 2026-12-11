/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.FourBitQuadraticSwitch
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example : ∃ f : BoolCube 4 → ℝ, ∀ i : Fin 4, boolInfluence f i=1/2 := by
  obtain ⟨f,_,_,_,h⟩ := four_bit_quadratic_switch
  exact ⟨f,fun i => (h i).1⟩
