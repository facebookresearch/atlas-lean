/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CalibratedRetryDeadlineReversal
import Mathlib.Tactic

-- Number of all-miss words out of a shared 14 tickets for the hidden environment
-- and 6 tickets per attempt. The counter extends each still-waiting word by one
-- allowed ticket, separately in the two environments.
private def missWords (k : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => ∑ _ ∈ Finset.range k, missWords k n
private def first (n : ℕ) := 5*missWords 1 n+9*missWords 3 n
private def second (n : ℕ) := 12*missWords 2 n+2*missWords 4 n

example : first 1=second 1 ∧ second 2<first 2 ∧ first 6<second 6 ∧
    6^3*first 2+6^2*first 3+6*first 4+first 5>
      6^3*second 2+6^2*second 3+6*second 4+second 5 := by decide
