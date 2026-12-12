/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.DisjointAdjacentSwapVolume
import Mathlib.Tactic

/-! # Reports of disjoint neighboring swaps

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1.1, Definitions 5.1–5.3, pp. 132–133. Vadhan uses words of aligned symbols and substitution neighborhoods. The edit channel here transposes disjoint neighboring positions; the proof counts reports rather than scripts. -/

open MathlibExt.InformationTheory.DisjointAdjacentSwapVolume
namespace DisjointAdjacentSwapVolumeTest
-- Three successive boundaries of 0101 are active, but only the first and last can
-- be swapped together. A repeated leading zero in 001 is not an additional report.
example : ways [0,1,0,1] 2=5 ∧ (ball [0,0,1] 1).card=2 := by decide +kernel
end DisjointAdjacentSwapVolumeTest
