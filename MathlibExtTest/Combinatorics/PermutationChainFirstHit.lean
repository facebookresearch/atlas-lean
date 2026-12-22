/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.PermutationChainFirstHit
import Mathlib.Tactic

/-! # First hits along permutation chains

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.6, Problem 3.9, p. 77; §4.2, hitting properties, pp. 93–95. Vadhan asks about hitting samplers and studies walk hitting. The probes here are nested sets along a without-replacement order, not independent points or an expander walk. -/

open MathlibExt.Combinatorics.PermutationChainFirstHit Finset
namespace PermutationChainFirstHitTest
-- Mark a set exactly when it contains true. Of the two orders of the Boolean ground
-- set, just one first hits at the singleton true and one first hits at the whole set.
example : tally (fun S : Finset Bool ↦ decide (true ∈ S)) univ (some {true})=1 ∧
    tally (fun S : Finset Bool ↦ decide (true ∈ S)) univ (some univ)=1 := by decide +kernel
end PermutationChainFirstHitTest
