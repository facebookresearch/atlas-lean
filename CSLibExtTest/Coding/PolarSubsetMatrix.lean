/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.PolarSubsetMatrix
import Mathlib.Tactic.FinCases

open Cslib.CodingTheory.PolarSubset Matrix

-- All sixteen entries in literal 00,01,10,11 order on both axes.
example : polarMatrix 2 = (!![1, 0, 0, 0; 1, 1, 0, 0; 1, 0, 1, 0; 1, 1, 1, 1] :
    Matrix (Fin 4) (Fin 4) (ZMod 2)) := by
  ext i j
  rw [polarMatrix_testBit]
  change Fin 4 at i j
  fin_cases i <;> fin_cases j <;> decide

-- A single input at address 01 contributes to 00 and 01. Transposing would give 01 and 11;
-- reversing the two bits on just one axis would give 00 and 10.
example : (![0, 1, 0, 0] : Fin 4 → ZMod 2) ᵥ* polarMatrix 2 = ![1, 1, 0, 0] := by
  trans transform 2 (![0, 1, 0, 0] : Fin 4 → ZMod 2)
  · exact (transform_eq_vecMul 2 _).symm
  · decide

-- At depth three, index five has just its least and most significant bits set.
example : address 3 ({0, 2} : Finset (Fin 3)) = (5 : Fin 8) := by
  apply Fin.ext
  rw [address_val]
  decide

-- Zero index bits still give one coordinate, not an empty transformation.
example (z : Fin 1 → ZMod 2) : z ᵥ* polarMatrix 0 = z := (transform_eq_vecMul 0 z).symm
