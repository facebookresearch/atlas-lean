/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.Probability.LexicographicFeaturePriorityCensus
public meta import CSLibExt.Algorithms.Lean.Probability.LexicographicFeaturePriorityCensus

open LexFeatures
private def signedReading (i : Nat) : Int := if i=0 then 0 else if i=1 then 1 else -1
#guard favors signedReading [0,1,2]
#guard !favors signedReading [0,2,1]
