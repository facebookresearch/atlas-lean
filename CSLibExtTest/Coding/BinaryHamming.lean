/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.BinaryHamming

open Cslib.CodingTheory.BinaryHamming Cslib.CodingTheory.LinearCode

-- One check bit still defines a code, but the distance-three theorem starts at two check bits.
example : Fintype.card (Position 1) = 1 ∧ Module.finrank (ZMod 2) (code 1) = 0 := by
  simpa using length_dimension 1

example : (code 2).minDist = 3 := minDist_eq_three 2 (by decide)

-- The two-check-bit code fills the three-bit cube with two disjoint balls of four words.
example : Nat.card (code 2) * 4 = 8 := by
  have h := (perfect 2 (by decide)).1
  rw [(length_dimension 2).1] at h
  exact h

example (y : Position 2 → ZMod 2) : ∃! c : code 2, hammingDist y c.val ≤ 1 :=
  (perfect 2 (by decide)).2 y
