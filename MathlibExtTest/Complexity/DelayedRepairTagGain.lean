/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.DelayedRepairTagGain
import Mathlib.Tactic

-- Count complete shuffles of six distinct tokens, grouping next-token choices
-- into higher priority, lower priority, and one of the remaining repair tags.
private def wins : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0,_,_,_ => 0
  | n+1,h,s,target =>
    h*wins n (h-1) s target+(n+1-h-s)*wins n h s target+
      s*(if s=target then (if h=0 then n.factorial else 0) else wins n h (s-1) target)

example : (∑ j∈Finset.range 5,wins 6 j 2 2)=1200 ∧
    (∑ j∈Finset.range 5,wins 6 j 2 1)=2088 ∧
    (2088-1200)*150=37*(5*(Nat.factorial 6)) := by decide
