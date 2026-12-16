/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostRing

namespace CSLibExtTest.EulerianTurningCostJunction

open MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost

example : junctionMate true 7 = 0 := by decide

example : junctionMate false 7 = 6 := by decide

example : junctionMate false (junctionRail true 0) = junctionTerminal false true := by decide

example : ∃ i j : Fin 3, i ≠ j ∧
    junctionMate false (junctionRail true i) = junctionRail true j ∧
    junctionMate true (junctionRail false i.rev) = junctionRail false j.rev :=
  (exists_closed_junction_rails_iff false true).mpr (by decide)

example : ¬ ∃ i j : Fin 3, i ≠ j ∧
    junctionMate true (junctionRail true i) = junctionRail true j ∧
    junctionMate true (junctionRail false i.rev) = junctionRail false j.rev := by
  rw [exists_closed_junction_rails_iff]
  exact not_not_intro rfl

example : (junctionRingGraph (n := 3) (by decide)).degree (.inl 0) = 8 :=
  junctionRing_degree_junction (by decide) 0

example : (junctionRingGraph (n := 3) (by decide)).degree (.inr (0, true)) = 1 :=
  junctionRing_degree_terminal (by decide) 0 true

example : junctionRingPortEdge (2 : Fin 3) (junctionRail true 0) =
    junctionRingPortEdge 0 (junctionRail false 2) :=
  junctionRingPortEdge_join 2 0

end CSLibExtTest.EulerianTurningCostJunction
