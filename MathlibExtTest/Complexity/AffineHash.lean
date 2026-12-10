/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.AffineHash

/-! # Tests for pairwise-independent affine hashes -/

namespace MathlibExt.Complexity.AffineHash

private def x0 : Bits 2 := 0
private def x1 : Bits 2 := fun j => if j = 1 then 1 else 0
private def out0 : Bits 1 := 0
private def out1 : Bits 1 := fun _ => 1

-- The shift contributes to the output even at the zero input.
example : eval ((0 : Matrix (Fin 1) (Fin 2) (ZMod 2)), out1) x0 = out1 := by
  decide +kernel

-- A rectangular matrix reads the second coordinate, not the first.
private def secondCoordinate : Seed 2 1 := (Matrix.of fun _ j => x1 j, out0)

example : eval secondCoordinate x0 = out0 ∧ eval secondCoordinate x1 = out1 := by
  decide +kernel

-- With two input bits and one output bit, there are eight seeds and each pair gets two.
-- These examples enumerate the actual seed space, rather than using the general theorem.
example : jointCount eval x0 x1 out0 out0 = 2 ∧ jointCount eval x0 x1 out0 out1 = 2 ∧
    jointCount eval x0 x1 out1 out0 = 2 ∧ jointCount eval x0 x1 out1 out1 = 2 := by
  decide +kernel

-- Counts use the supplied order of inputs and outputs, even for a nonuniform family.
example : jointCount (fun (_ : Unit) (x : Bool) => x) false true false true = 1 ∧
    jointCount (fun (_ : Unit) (x : Bool) => x) false true true false = 0 := by
  decide +kernel

-- Repeating the same input does not give independent outputs.
example : jointCount eval x0 x0 out0 out1 = 0 := by
  decide +kernel

example : jointProbability eval x0 x1 out1 out0 = 1 / 4 := by
  decide +kernel

end MathlibExt.Complexity.AffineHash
