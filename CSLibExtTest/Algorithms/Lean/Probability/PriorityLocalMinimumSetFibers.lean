/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.Probability.PriorityLocalMinimumSetFibers
public meta import CSLibExt.Algorithms.Lean.Probability.PriorityLocalMinimumSetFibers

open LocalMinOrder Finset
private def path (i : Fin 3) : Finset (Fin 3) := if i=1 then {0,2} else {1}
#guard minima path ∅ [0,1,2] == {0}
#guard minima path ∅ [2,0,1] == {0,2}
#guard ways path {0,2} 3 univ == 2
