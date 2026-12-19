/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.Probability.SharedTossAgreementLayerCensus
public meta import CSLibExt.Algorithms.Lean.Probability.SharedTossAgreementLayerCensus

open CoinOverlap
#guard (layer 3 1).card == 3
#guard (layer 3 0).card == 1
