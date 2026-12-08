/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Decidability.MatrixScalarReachability
import Mathlib.LinearAlgebra.Matrix.Notation

/-! Regression tests for scalar reachability in a matrix semigroup. -/

open Cslib.Decidability.MatrixScalarReachability

private def upper : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 0, 0]
private def lower : Matrix (Fin 2) (Fin 2) ℤ := !![0, 0; 1, 0]
private def e₀ : Fin 2 → ℤ := ![1, 0]
private def e₁ : Fin 2 → ℤ := ![0, 1]

-- The row and column are not interchangeable: the upper-right entry is 1, not 0.
example : dotProduct (Matrix.vecMul e₀ upper) e₁ = 1 := by decide
example : dotProduct (Matrix.vecMul e₁ upper) e₀ = 0 := by decide
example : Reachable [upper] e₀ e₁ 1 :=
  (reachable_iff_exists_fold _ _ _ _).2 ⟨0, [], by decide⟩

-- The same two factors give different scalars when their order is reversed.
example : Reachable [upper, lower] e₀ e₀ 1 :=
  (reachable_iff_exists_fold _ _ _ _).2 ⟨0, [1], by decide⟩
example : Reachable [upper, lower] e₀ e₀ 0 :=
  (reachable_iff_exists_fold _ _ _ _).2 ⟨1, [0], by decide⟩

example : ¬Reachable [] e₀ e₁ 0 := not_reachable_nil _ _ _
example : Reachable [upper] 0 e₁ 0 := (reachable_zero_left_iff _ _ _).2 (by simp)
example : ¬Reachable [upper] 0 e₁ 1 := by rw [reachable_zero_left_iff]; decide
