/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.FourEntrantGradeDesign
import Mathlib.Tactic

open Finset

-- Play all six duels explicitly; bit j*(j-1)/2+i selects the winner when i<j tie.
private def beats (hi bits i j : ℕ) : Bool :=
  if (i<hi) ≠ (j<hi) then decide (i<hi) else
    if i<j then bits.testBit (j*(j-1)/2+i) else !(bits.testBit (i*(i-1)/2+j))
private def bad (hi : ℕ) := (range 64).filter fun bits =>
  ∀ i : Fin 4,∃ j : Fin 4,j≠i ∧ beats hi bits j i=true
private def fails (l h : ℕ) := ∑ j∈range 5,Nat.choose 4 j*l^(4-j)*h^j*(bad j).card

example : (bad 0).card=32 ∧ (bad 3).card=16 ∧
    16*fails 3 2<625*fails 1 1 := by decide
