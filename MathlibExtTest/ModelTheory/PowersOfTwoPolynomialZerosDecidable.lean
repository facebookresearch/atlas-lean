/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.ModelTheory.PowersOfTwoPolynomialZerosDecidable
meta import MathlibExt.ModelTheory.PowersOfTwoPolynomialZerosDecidable

open MathlibExt.ModelTheory.PowersOfTwoPolynomialZerosDecidableAIMLogicProblem121Wanted

-- The first root of 2^n - 4 occurs at n = 2, not at n = 0 or n = 1.
#guard hasZeroAtPowersOfTwoBelow [(1, [1]), (-4, [])] 3
#guard !hasZeroAtPowersOfTwoBelow [(1, [1]), (-4, [])] 2

example : HasZeroAtPowersOfTwo [(1, [1]), (-4, [])] :=
  ⟨fun _ ↦ 2, rfl⟩

-- This input has no root at all; failure of a bounded search alone would not show that.
#guard !hasZeroAtPowersOfTwoBelow [(1, [1]), (-3, [])] 6

example : ¬ HasZeroAtPowersOfTwo [(1, [1]), (-3, [])] := by
  rintro ⟨n, h⟩
  simp [evalAtPowersOfTwo] at h
  generalize h0 : n 0 = k at h
  cases k with
  | zero => simp at h
  | succ k =>
    rw [Int.pow_succ] at h
    omega

-- Mixed arities: only the third coordinate is constrained, and the constants have arity zero.
#guard hasZeroAtPowersOfTwoBelow [(-1, [0, 0, 1]), (4, [])] 3
#guard !hasZeroAtPowersOfTwoBelow [(-1, [0, 0, 1]), (4, [])] 2

example : HasZeroAtPowersOfTwo [(-1, [0, 0, 1]), (4, [])] :=
  ⟨fun j ↦ if j = 2 then 2 else 0, rfl⟩

-- Repeated monomials and signed cancellation; then the empty polynomial at arity zero.
#guard hasZeroAtPowersOfTwoBelow [(4, [2, 0]), (-3, [2]), (-1, [2])] 1
#guard hasZeroAtPowersOfTwoBelow [] 0
#guard !hasZeroAtPowersOfTwoBelow [(1, [])] 1
