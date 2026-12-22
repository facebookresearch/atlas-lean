/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.ContextFree.UnitChainRuleCensus
public meta import CSLibExt.Computability.Languages.ContextFree.UnitChainRuleCensus

open ChainCensus
#guard consecutive 2 3 == [2,3,4]
#guard ((List.range 4).map (fun i => (consecutive i (4-i)).length)).sum == 10
#guard (consecutive 8 0).isEmpty
