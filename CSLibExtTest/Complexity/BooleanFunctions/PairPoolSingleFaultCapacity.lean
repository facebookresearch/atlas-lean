/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.BooleanFunctions.PairPoolSingleFaultCapacity
public meta import CSLibExt.Complexity.BooleanFunctions.PairPoolSingleFaultCapacity

open PoolFault
example : ∃ S : Finset (Finset Nat),Fits 3 S ∧ S.card=5 := (capacity 3 5).2 (by decide)
