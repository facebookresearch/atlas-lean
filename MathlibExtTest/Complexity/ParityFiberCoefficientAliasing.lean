/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ParityFiberCoefficientAliasing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

open scoped symmDiff

example {n : ℕ} (f : BoolCube n → ℝ) (S U : Finset (Fin n)) (nz : boolFourierCoeff n f S≠0)
    (z : boolFourierCoeff n f U=0) : ∃ B : Finset (Fin n),B.Nonempty ∧ ∀ b : Bool,
    (𝔼 x,if cubeChi n B x=cubeVal b then f x*cubeChi n S x else 0)=boolFourierCoeff n f S/2 := by
  obtain ⟨B,nb,eq⟩ := (parity_fiber_coefficient_aliasing f).2 S U nz z
  refine ⟨B,nb,?_⟩; intro b
  have e := eq b; have m := ((parity_fiber_coefficient_aliasing f).1 B nb S).1 b
  dsimp only at e m; rw [m.1] at e; linarith
