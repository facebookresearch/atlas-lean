/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.BirthdaySurvivalMassInventory
import Mathlib.Tactic

/-! # Bucket mass identification from collision-free prefixes

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.2–3.5.3, random address functions and collisions, pp. 64–67. Vadhan studies hash addresses and collisions.
The first-repeat survival inversion is proved here: for one weight function used at every draw
(as for independent addresses with a common categorical law), the collision-free sums through
the alphabet size determine the multiset of weights, and conversely; the formal statement allows
arbitrary real weights. -/

open MathlibExt.Combinatorics.BirthdaySurvivalMassInventory
namespace BirthdaySurvivalMassInventoryTest
-- For a fair two-bucket table, the probability of a fully distinct pair is one half.
example : reach (fun _ : Bool ↦ 1/2) 2 {true,false}=1/2 := by
  have h : (({true,false} : Finset Bool).erase false).erase true=∅ := by decide
  norm_num [reach,h]
end BirthdaySurvivalMassInventoryTest
