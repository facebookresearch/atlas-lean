/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Words.TwoFactorShortestSuperstring
public meta import MathlibExt.Combinatorics.Words.TwoFactorShortestSuperstring

open FactorJoin
#guard glue [1,2,1] [1,2] == [1,2,1,2]
#guard glue [1,2] [2,1] == [1,2,1]
#guard glue [2,1] [1,2] == [2,1,2]
#guard glue ([] : List Nat) [1] == [1]
example : (∀ z,([1,2] : List Nat) <:+: z ∧ [2,1] <:+: z → 3≤z.length) := by
  have h := (shortest [1,2] [2,1]).2 [1,2,1]
  exact (h.2 (by decide +revert)).2
