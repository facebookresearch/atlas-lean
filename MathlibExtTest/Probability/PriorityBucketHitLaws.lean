/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.PriorityBucketHitLaws
import Mathlib.Tactic

/-! # Priority retention in capped hash buckets

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.2–3.5.3, Definition 3.21 and the static dictionary construction, pp. 64, 66–67. Vadhan analyzes collision-free static storage using a union bound. Here collisions are allowed and a priority rule determines which keys remain accessible; exact counts use full independence. -/

open MathlibExt.Probability.PriorityBucketHitLaws Finset
namespace PriorityBucketHitLawsTest
open Classical
-- In two buckets with three higher-priority rivals, a bucket of capacity two retains
-- a queried key in 1+3 of the eight tables on the rivals.
example : #{h : Fin 3 → Bool | Hit univ 2 h false} = 4 := by rw [retained]; decide +kernel
example : #{h : Fin 3 → Bool | Hit univ 1 h false} = 1 := by rw [retained]; decide +kernel
-- Capacity zero retains nothing.
example : #{h : Fin 3 → Bool | Hit univ 0 h false} = 0 := by rw [retained]; decide +kernel
-- With only two higher-priority keys, the third key is free, which doubles the count
-- of maps of those two keys that avoid the queried bucket.
example : #{h : Fin 3 → Bool | Hit ({0,1} : Finset (Fin 3)) 1 h false} = 2 := by
  rw [retained]; decide +kernel
end PriorityBucketHitLawsTest
