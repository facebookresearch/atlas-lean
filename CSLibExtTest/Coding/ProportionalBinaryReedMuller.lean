/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.ProportionalBinaryReedMuller
import Mathlib.Tactic

/-! # Rounding and exact parameters of binary Reed–Muller codes -/

namespace Cslib.CodingTheory.ProportionalBinaryReedMullerTest

open ProportionalBinaryReedMuller LinearCode Module Finset
open scoped ENat

-- At τ=1/3, five and six variables straddle an order jump. The normalized distance
-- drops from 1/2 to 1/4 although the absolute distance is 16 at both lengths.
example : let r (m : ℕ) := ⌊(1 / 3 : ℝ) * m⌋₊
    r 5 = 1 ∧ r 6 = 2 ∧ finrank (ZMod 2) (binaryRM 5 (r 5)) = 6 ∧
    (binaryRM 5 (r 5)).minDist = 16 ∧ finrank (ZMod 2) (binaryRM 6 (r 6)) = 22 ∧
    (binaryRM 6 (r 6)).minDist = 16 := by
  have h5 : ⌊(1 / 3 : ℝ) * (5 : ℕ)⌋₊ = 1 :=
    (Nat.floor_eq_iff (by norm_num)).mpr (by constructor <;> norm_num)
  have h6 : ⌊(1 / 3 : ℝ) * (6 : ℕ)⌋₊ = 2 :=
    (Nat.floor_eq_iff (by norm_num)).mpr (by constructor <;> norm_num)
  dsimp only
  simp only [h5, h6, (parameters _ _).1, (parameters _ _).2]
  norm_num [Nat.choose, sum_range_succ]

-- At and above full order in two variables, all four binary truth-table coordinates are free.
example : finrank (ZMod 2) (binaryRM 2 3) = 4 ∧ (binaryRM 2 3).minDist = 1 := by
  have h := parameters 2 3
  norm_num [Nat.choose, sum_range_succ] at h
  exact h

end Cslib.CodingTheory.ProportionalBinaryReedMullerTest
