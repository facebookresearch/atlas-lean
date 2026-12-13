/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.Probability.SharedSuccessQuotaReplicaClockSeparation
public meta import CSLibExt.Algorithms.Lean.Probability.SharedSuccessQuotaReplicaClockSeparation

import Mathlib.Tactic
open QuotaReplica

private def slow (i : ℕ) : ℚ := if i = 0 then 0 else if i = 1 then 1/2 else 1
private def fast (i : ℕ) : ℚ := if i = 0 then 0 else if i = 1 then 1/4 else if i = 2 then 1/2 else 1
example : single (1/4) 2 slow = single (1/2) 2 fast := by norm_num [single,slow,fast]
example : paired (1/4) 2 slow = 25/256 := by norm_num [paired,single,slow]
example : paired (1/2) 2 fast = 5/32 := by norm_num [paired,single,fast]
