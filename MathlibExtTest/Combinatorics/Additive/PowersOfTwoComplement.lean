/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Order.Interval.Finset.Nat
import MathlibExt.Combinatorics.Additive.PowersOfTwoComplement

open MathlibExt.NumberTheory.PowersOfTwoAdditiveComplementErdosProblem221Wanted

-- On `[1, 32]`, the later bands contribute no additional points: their two residues
-- reduce to 0 and 1 modulo 5, and all their points in this interval already occur in band one.
private def earlyPoints : Finset ℕ :=
  (Finset.Icc 5 32).filter (fun a => a % 5 = 0 ∨ a % 5 = 1)

-- The exact slice checks both residue classes, excluding 1 (which is not the successor
-- of a positive multiple of 5).
example : earlyPoints = {5, 6, 10, 11, 15, 16, 20, 21, 25, 26, 30, 31} := by decide

example : earlyPoints.card = 12 := by decide

-- At the start of the first scale, 32 uses a positive multiple of 5;
-- at 35, the nonzero residue comes from subtracting 1 first.
example : 32 = 2 ^ 1 + 30 ∧ 30 ∈ earlyPoints ∧ 30 % 5 = 0 := by decide
example : 35 = 2 ^ 2 + 31 ∧ 31 ∈ earlyPoints ∧ 31 % 5 = 1 := by decide

example : thinComplementOfPowersOfTwo := thinComplementOfPowersOfTwo_holds
