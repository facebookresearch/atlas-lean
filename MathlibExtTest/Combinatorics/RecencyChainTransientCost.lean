/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.RecencyChainTransientCost
import Mathlib.Tactic

/-! # Transient cost of move-to-front chains

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.3, static dictionary hashing, pp. 66–67; §2.4.2, finite walk evolution, p. 36. Vadhan describes static address collisions and finite Markov evolution. The self-organizing chains and their finite-time cost are proved here. -/

open MathlibExt.Combinatorics.RecencyChainTransientCost
namespace RecencyChainTransientCostTest
-- Initially true does not precede false. A single request moves true first with probability 3/4.
example : front (fun k : Bool ↦ if k then 3/4 else 1/4) (fun _ _ ↦ 0) 1 true false=3/4 := by
  norm_num [front,Fintype.sum_bool]
end RecencyChainTransientCostTest
