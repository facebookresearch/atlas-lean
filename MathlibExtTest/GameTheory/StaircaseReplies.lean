/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.StaircaseReplies
import Mathlib.Tactic

open MathlibExt.GameTheory.StaircaseReplies

-- Odd heaps 1 and 3 have XOR 2. Both odd-heap reduction and even-step deposit are possible.
example : 3 ∈ replacements 1 2 ∧ 1 ∈ replacements 3 0 ∧ 3 ∉ replacements 1 1 := by decide
example : ([1, 3].set 0 3).foldl Nat.xor 0 = 0 ∧ ([1, 3].set 1 1).foldl Nat.xor 0 = 0 := by decide
