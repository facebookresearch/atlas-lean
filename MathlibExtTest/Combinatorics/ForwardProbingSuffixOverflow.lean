/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.ForwardProbingSuffixOverflow
import Mathlib.Tactic

/-! # Suffix certificates for forward bucket spill

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.3, static dictionary construction, pp. 66–67. Vadhan analyzes hashing into a collision-free table. The deterministic forward-only overflow model and its optimality certificate are derived here, rather than an average-cost estimate for circular linear probing. -/

open MathlibExt.Combinatorics.ForwardProbingSuffixOverflow Finset
namespace ForwardProbingSuffixOverflowTest
-- A spare slot early in the table cannot absorb later excess. Overall capacity equals
-- arrivals, but the last two buckets alone receive four keys for two slots.
private def arr (i : ℕ) := if i=1 then 3 else if i=2 then 1 else 0
private def cap (i : ℕ) := if i=0 then 2 else 1
example : spill arr cap 3 = 2 ∧ suffix arr 0 3 = suffix cap 0 3 ∧
    suffix arr 1 3 - suffix cap 1 3 = 2 := by decide +kernel
end ForwardProbingSuffixOverflowTest
