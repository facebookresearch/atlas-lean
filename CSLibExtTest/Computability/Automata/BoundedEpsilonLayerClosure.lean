/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.BoundedEpsilonLayerClosure
public meta import CSLibExt.Computability.Automata.BoundedEpsilonLayerClosure

open SilentLayers
private def edge (i j : Fin 4) := decide (j.val=i.val+1)
#guard reach edge 2 {0} == {0,1,2}
#guard reach edge 3 {0} == Finset.univ
#guard reach edge 20 ∅ == ∅
