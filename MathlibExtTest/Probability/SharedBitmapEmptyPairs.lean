/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.SharedBitmapEmptyPairs
import Mathlib.Tactic

/-! # Joint empty bucket counts of shared sketches

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.2–3.5.3, Definition 3.21, p. 64 and the dictionary analysis, pp. 66–67. Vadhan bounds pair collisions in static hashing. The exact mixed occupancy calculation for a shared fully independent table is derived here. -/

open MathlibExt.Probability.SharedBitmapEmptyPairs Finset
namespace SharedBitmapEmptyPairsTest
-- On two keys and three buckets, let the first sketch use both keys and the second only
-- key zero. Four of nine functions avoid one common bucket; only two avoid distinct buckets.
example : #{h : Fin 2 → Fin 3 | (∀ i, h i ≠ 0) ∧ h 0 ≠ 0} = 4 ∧
    #{h : Fin 2 → Fin 3 | (∀ i, h i ≠ 0) ∧ h 0 ≠ 1} = 2 := by decide +kernel
-- The second bitmap always has two empty buckets. The product total is 24 on all nine maps.
example : (∑ h : Fin 2 → Fin 3, (#{a | ∀ i, h i ≠ a}) * #{b | h 0 ≠ b}) = 24 := by decide +kernel
end SharedBitmapEmptyPairsTest
