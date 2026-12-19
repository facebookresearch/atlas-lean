/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.OverlappingRainbowSampleCount
import Mathlib.Tactic

/-! # Joint rainbow counts for overlapping samples

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.5, Definition 3.31 and Proposition 3.33, p. 72; §3.6, Problem 3.2, pp. 73–74. Vadhan defines multiwise uniform hashing and asks about designs with small intersections. The exact joint colorful-event count, rather than just a single sample probability, is derived here. -/

open MathlibExt.Combinatorics.OverlappingRainbowSampleCount
namespace OverlappingRainbowSampleCountTest
-- Two pairs with one common vertex in a palette of three have twelve joint colorful
-- assignments, not the six assignments that make all three vertices different.
example : (3:ℕ).descFactorial 1*(3-1).descFactorial 1*(3-1).descFactorial 1=12 := by decide +kernel
end OverlappingRainbowSampleCountTest
