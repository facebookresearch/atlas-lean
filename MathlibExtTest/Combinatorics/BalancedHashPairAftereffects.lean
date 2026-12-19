/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.BalancedHashPairAftereffects
import Mathlib.Tactic

/-! # Conditioned collisions in balanced tables

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.2–3.5.3, Definition 3.21 and dictionary collisions, pp. 64, 66–67. Vadhan discusses collisions when a hash table is built. The conditional pair counts at fixed equal bucket loads are proved here. -/

open MathlibExt.Combinatorics.BalancedHashPairAftereffects
namespace BalancedHashPairAftereffectsTest
-- Within a two-key bucket the other key collides but a key never collides with itself.
example : edge (fun v : Bool × Bool ↦ v.1) (false,false) (false,true)=1 ∧
    edge (fun v : Bool × Bool ↦ v.1) (false,false) (false,false)=0 := by norm_num [edge]
end BalancedHashPairAftereffectsTest
