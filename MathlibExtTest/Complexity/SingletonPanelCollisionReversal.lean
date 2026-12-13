/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SingletonPanelCollisionReversal
import Mathlib.Tactic

open Finset

-- Count words with exactly one marked ticket, not a simplified power of a marginal.
private def solo (k n w : ℕ) := ∑ mask∈range (2^k),
  if (∑ j∈range k,if mask.testBit j then 1 else 0)=1 then
    ∏ j∈range k,(if mask.testBit j then w else n-w) else 0

example : solo 3 7 1=solo 3 7 4 ∧ solo 4 7 1≠solo 4 7 4 ∧
    solo 4 15 1=solo 4 15 8 ∧ solo 3 15 1≠solo 3 15 8 := by decide
