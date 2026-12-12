/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.RecoverCoordinatePermutation
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (f g : BoolCube n → ℝ) (σ : Equiv.Perm (Fin n))
    (rename : ∀ x, g x = f (x ∘ σ.symm)) (sep : Function.Injective
      (fun i : Fin n => boolFourierCoeff n f {i})) (i j : Fin n) :
    boolFourierCoeff n g {i} = boolFourierCoeff n f {j} ↔ j = σ i := by
  have h := recover_coordinate_permutation f g σ rename
    (fun j => boolFourierCoeff n f {j}) (fun j => boolFourierCoeff n g {j}) 0
    (by simp) (by simp) (fun i j ne => by simpa using abs_pos.mpr (sub_ne_zero.mpr (sep.ne ne)))
  simpa [sub_eq_zero] using h.1 i j
