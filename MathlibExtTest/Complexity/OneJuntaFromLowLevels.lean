/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.OneJuntaFromLowLevels
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (f : BoolCube n → ℝ) (sg : ∀ x, f x=1 ∨ f x= -1)
    (mass : 1 ≤ boolFourierCoeff n f ∅ ^2 + ∑ i : Fin n,boolFourierCoeff n f {i} ^2) :
    ∃ s : ℝ, (s=1 ∨ s= -1) ∧ (boolDist f (fun _ => s) ≤ 0 ∨
      ∃ i : Fin n, boolDist f (fun x => s*cubeVal (x i)) ≤ 0) := by
  obtain ⟨C,_,h⟩ := one_junta_from_low_levels; simpa using h n f sg 0 le_rfl (by simpa using mass)
