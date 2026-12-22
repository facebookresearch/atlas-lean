/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.Probability.RandomSafePrefixDeletionInverse
public meta import CSLibExt.Algorithms.Lean.Probability.RandomSafePrefixDeletionInverse

open PrefixLoss
private def ok (U : Finset Bool) : Bool := U.card < 2
#guard safeLength ok [true,false] == 1
#guard safeLength ok [true] == 1
