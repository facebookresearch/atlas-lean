/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.LinearCodeOperationCounts
import Mathlib.Algebra.Field.ZMod

open Cslib.CodingTheory.LinearCode Matrix

private abbrev F := ZMod 3
private def G : Matrix (Fin 2) (Fin 3) F := !![1, 0, 1; 0, 1, 1]
private def H : Matrix (Fin 1) (Fin 3) F := !![1, 1, 2]

-- The encoded message 1,2 is 1,2,0. Its syndrome is zero, but changing
-- the third symbol to one gives a nonzero syndrome with the same arithmetic cost.
example : countedEncode G ![1, 2] = (![1, 2, 0], 12) ∧
    countedSyndrome H ![1, 2, 0] = (![0], 6) ∧ countedSyndrome H ![1, 2, 1] = (![2], 6) := by
  rw [countedEncode_eq, (countedSyndrome_eq _ _).1, (countedSyndrome_eq _ _).1]
  decide +kernel

-- With no check rows, checking membership requires no field arithmetic.
example (n : ℕ) (H₀ : Matrix (Fin 0) (Fin n) F) (y : Fin n → F) :
    (countedSyndrome H₀ y).2 = 0 := by rw [(countedSyndrome_eq H₀ y).1]; simp
