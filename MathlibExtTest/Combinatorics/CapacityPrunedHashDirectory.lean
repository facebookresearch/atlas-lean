/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.CapacityPrunedHashDirectory
import Mathlib.Tactic

/-! # Minimum capacity-feasible prefix directory

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.3, dictionary storage at finite hash addresses, pp. 66–67. Vadhan seeks a fixed table free of static key collisions. The binary directory, local capacity constraint and optimal pruning are derived for supplied full-address loads. -/

open MathlibExt.Combinatorics.CapacityPrunedHashDirectory
namespace CapacityPrunedHashDirectoryTest
-- The left prefix contains two keys and its empty child is a real bucket only if it
-- splits. At capacity two the optimal directory splits the root but stops on both children.
example : prune 2 (.fork (.fork (.full 2) (.full 0)) (.full 1))=.split .stop .stop := by
  decide +kernel
end CapacityPrunedHashDirectoryTest
