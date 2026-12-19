/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.ThreeBinPackingCensus
public meta import CSLibExt.Computability.Complexity.ThreeBinPackingCensus

open PackingCensus
#guard count [] 0 0 0 == 1
#guard count [1,1] 1 1 1 == 6
#guard count [0,0,0] 0 0 0 == 27
