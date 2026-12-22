/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.ControlTheory.Hybrid.ModeReachability

open ControlTheory.Hybrid ControlTheory.Hybrid.ClosedInvariantAutomaton

private abbrev Point := EuclideanSpace ℝ (Fin 1)

private def twoModes (guardSet : Set Point) : ClosedInvariantAutomaton Bool Unit 1 where
  initial := {(false, 0)}
  invariant _ := Set.univ
  flow _ _ := {0}
  source _ := false
  target _ := true
  guard _ := guardSet
  reset _ _ := {0}

private theorem graphReachable (guardSet : Set Point) : (twoModes guardSet).ModeReachable true :=
  ⟨(false, 0), rfl, .single ⟨(), rfl, rfl⟩⟩

-- Mode edges record their endpoints even when a guard disables the jump.
example : (twoModes ∅).ModeReachable true := graphReachable ∅

-- With an unrestricted guard, every source coordinate can jump to zero at the target.
example : ∃ y : Point, (twoModes Set.univ).Reachable (true, y) :=
  (modeReachable_iff_exists_reachable (H := twoModes Set.univ) true
    (fun _ x => ⟨0, .step x 0 trivial rfl trivial⟩)).mp (graphReachable Set.univ)
