/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.CleanChainEndpointCollision
import Mathlib.Tactic

/-! # Conditional endpoint collisions in an address chain

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.2–3.5.3, Definition 3.21, p. 64 and dictionary tables, pp. 66–67. Vadhan discusses random hash addresses and pair collisions. The chain conditioning and its exact endpoint counts for fully independent addresses are proved here. -/

open MathlibExt.Combinatorics.CleanChainEndpointCollision
namespace CleanChainEndpointCollisionTest
-- With two buckets the chain returns exactly after an even number of steps.
example : count 2 true true=1 ∧ count 3 true true=0 := by decide
end CleanChainEndpointCollisionTest
