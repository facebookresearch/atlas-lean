/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.OXRMaskedParityTest
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} {R : Type} [Fintype R] [Nonempty R] (live : R → Finset (Fin n))
    (r : R) (i : Fin n) (x y : BoolCube n) :
    (if cubeVal (x i) = 1 ∧ cubeVal (y i) = cubeVal (!(y i == (if i ∈ live r then x i else true)))
      then (1:ℝ) else 0) = 0 :=
  (oxr_masked_parity_test live (fun _ => 1) (fun _ => Or.inl rfl)).1 r i x y
