/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.EulerianTransitionGraph
public import MathlibExtTest.Combinatorics.SimpleGraph.EulerianTurningCost

namespace MathlibExtTest.EulerianTransitionGraph

open SimpleGraph.EdgeIndexedMultigraph
open MathlibExtTest.EulerianTurningCost

example : (quad.transitionGraph circA.transitionSystem).Connected :=
  quad.transitionGraph_connected_of_isEulerian circA_eulerian

example : (transitionPairGraph circA.transitionSystem).Connected :=
  (quad.transitionGraph_connected_iff_pairGraph _
    (isTransitionSystem_transitionSystem circA_eulerian)).mp
    (quad.transitionGraph_connected_of_isEulerian circA_eulerian)

example : ∃ (u : Fin 2) (p : quad.IndexedWalk u u), p.IsEulerian ∧ p.turningCost crossCost = 0 :=
  quad.exists_zeroCostCircuit_of_connected_transitionGraph circA.transitionSystem
    (isTransitionSystem_transitionSystem circA_eulerian) crossCost
    ((turningCost_eq_zero_iff_transitionSystem crossCost circA_eulerian).mp circA_cost)
    (quad.transitionGraph_connected_of_isEulerian circA_eulerian)

end MathlibExtTest.EulerianTransitionGraph
