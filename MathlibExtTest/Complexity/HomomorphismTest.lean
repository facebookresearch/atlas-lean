/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.HomomorphismTest
import Mathlib.Data.ZMod.Basic

/-! # Finite examples for plurality testing -/

open MathlibExt.Complexity.HomomorphismTest

private def corrupt (x : ZMod 23) : ZMod 23 := if x = 0 then 1 else x

-- One altered output in an odd-order group. At zero, all 23 difference votes are zero.
example : (voters corrupt 0 0).card = 23 ∧ (voters corrupt 0 1).card = 0 := by decide +kernel

-- Enumerate the actual pairs rather than assuming that the three error events are disjoint.
example : (rejects corrupt).card = 67 ∧ (67 : ℚ) / 529 < 1 / 6 := by decide +kernel

-- A cubic nonlinearity on the group of order five has a genuine tie for the most frequent vote.
private def cubic (x : ZMod 5) : ZMod 5 := x ^ 3

example : (voters cubic 1 1).card = 2 ∧ (voters cubic 1 2).card = 2 ∧
    ∀ v, (voters cubic 1 v).card ≤ 2 := by decide +kernel

-- A constant nonzero shift of a homomorphism has perfect self-consistency of its difference
-- votes but fails every original addition test. These two tests must not be conflated.
private def shifted (x : ZMod 3) : ZMod 3 := x + 1

example : (rejects shifted).card = 9 ∧ ∀ x, (voters shifted x x).card = 3 := by decide +kernel
