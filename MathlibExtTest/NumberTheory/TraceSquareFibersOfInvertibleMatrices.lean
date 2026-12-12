/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.TraceSquareFibersOfInvertibleMatrices

import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod

open Matrix MetaMathlibExt

example : ({g : GL (Fin 2) (ZMod 2) | (g.val ^ 2).trace = 0}.ncard : ℤ) = 4 := by
  let primeTwo : Fact (Nat.Prime 2) := ⟨by decide⟩
  have h := (trace_of_the_square_fibers_on_invertible_two_by_two_matrices (ZMod 2) 0).2
  simpa [ZMod.ringChar_zmod_n] using h
