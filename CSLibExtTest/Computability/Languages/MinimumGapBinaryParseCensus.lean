/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.MinimumGapBinaryParseCensus
public meta import CSLibExt.Computability.Languages.MinimumGapBinaryParseCensus

open GapSplit
#guard ways 3 [3,2,1] == 1
#guard ways 3 [1,1,1] == 5
#guard ways 1 [2,0,1] == 0
