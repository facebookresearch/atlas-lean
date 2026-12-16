/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.Lattice.ShortIntegerSolution
import Mathlib.Data.Fin.VecNotation

open Cslib.Crypto.Lattice.ShortIntegerSolution MetaMathlibExt.BitstringEncoding

private def A : Matrix (Fin 1) (Fin 2) (ZMod 5) := fun _ _ => 1

-- The integer vector can be nonzero even when its matrix product vanishes modulo q.
example : IsSolution 1 A ![1, -1] := by
  rw [IsSolution, mem_kernel_iff]
  decide

example : ¬IsSolution 1 A ![0, 0] := by
  rw [IsSolution, mem_kernel_iff]
  decide

example : ¬IsSolution 1 A ![2, -2] := by
  rw [IsSolution, mem_kernel_iff]
  decide

example : ¬IsSolution 1 A ![1, 0] := by
  rw [IsSolution, mem_kernel_iff]
  decide

example : decodeVector 2 (bitEncode ([(true, 2), (false, 3)] : List (Bool × ℕ))) =
    some ![2, -3] := by decide

example : decodeVector 2 (bitEncode ([(true, 1)] : List (Bool × ℕ))) = none := by decide

example : decodeVector 2 [true] = none := by decide
