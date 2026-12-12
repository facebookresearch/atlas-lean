/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.BooleanFunctions.AlternatingUpsetLayerRank
public meta import CSLibExt.Complexity.BooleanFunctions.AlternatingUpsetLayerRank

open ParityLayers
private def parity (S : Finset Bool) := decide (S.card%2=1)
example : Chain parity 2 {false,true} := by
  refine ⟨{false,true},Finset.Subset.rfl,by decide,{false},by decide,by decide,trivial⟩
