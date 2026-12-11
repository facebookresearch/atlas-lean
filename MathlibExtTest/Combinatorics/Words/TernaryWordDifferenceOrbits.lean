/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Words.TernaryWordDifferenceOrbits
public meta import MathlibExt.Combinatorics.Words.TernaryWordDifferenceOrbits

open TernaryDifferences
#guard deltas 2 [0,2,2] == [1,2,0]
#guard deltas 0 [1,0,0] == deltas 2 [0,2,2]
#guard recover 0 [1,2,0] == [1,0,0]
