/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.GeometricStabilityRealization
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example (n : ℕ) (r : ℝ) (hr : r ∈ Set.Ioo (0 : ℝ) 1) (w : Fin (n + 1) → ℝ)
    (hw : ∀ k, 0 ≤ w k) : ∃ f : BoolCube n → ℝ, ∀ k : Fin (n + 1),
      (∑ S : Finset (Fin n) with S.card = k.val, boolFourierCoeff n f S ^ 2) = w k := by
  obtain ⟨f,eq⟩ := (geometric_stability_realization n r hr (fun _ => 0)).2.2 w hw
  exact ⟨f,fun k => congrFun eq k⟩
