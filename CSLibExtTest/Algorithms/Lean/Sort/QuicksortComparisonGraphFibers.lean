/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.Sort.QuicksortComparisonGraphFibers
public meta import CSLibExt.Algorithms.Lean.Sort.QuicksortComparisonGraphFibers

open PivotGraph
#guard ways 3 {0,1,2} ∅ {(0,1),(1,2)} == 2
#guard ways 3 {0,1,2} ∅ {(0,1),(1,2),(0,2)} == 4
#guard ways 3 {0,1,2} ∅ {(0,2)} == 0
#guard scan {0,1,2} ∅ [1,0,2] == {(0,1),(1,2)}
#guard scan {0,1,2} ∅ [2,0,1] == {(0,1),(0,2),(1,2)}
#guard ways 0 ∅ ∅ ∅ == 1
