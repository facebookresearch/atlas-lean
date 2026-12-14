/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.ControlTheory.Hybrid.ReachabilityInvariant

open ControlTheory.Hybrid

local notation "Point" => EuclideanSpace ℝ (Fin 0)

private def threeModes : ClosedInvariantAutomaton (Fin 3) Unit 0 where
  initial := {s | s.1 = 0}
  invariant := fun _ => Set.univ
  flow := fun _ _ => Set.univ
  source := fun _ => 0
  target := fun _ => 1
  guard := fun _ => Set.univ
  reset := fun _ _ => Set.univ

private def safeModes : Set (Fin 3 × Point) := {s | s.1 ≠ 2}

private theorem safeModes_inductive : threeModes.IsInductiveRegion safeModes := by
  apply threeModes.isInductiveRegion_of_segments
  · intro s hs
    have hs₀ : s.1 = 0 := hs
    exact fun heq => (by decide : (0 : Fin 3) ≠ 2) (hs₀.symm.trans heq)
  · intro l _ _ _ _ _ _ hs
    exact hs
  · intro e s t hJump _
    cases hJump
    exact (by decide : (1 : Fin 3) ≠ 2)

-- The enabled 0-to-1 edge really reaches mode 1 from an initial state.
example (x : Point) : threeModes.Reachable (1, x) := by
  have h : threeModes.JumpStep () (0, x) (1, x) :=
    .step x x (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _)
  exact (threeModes.reachable_iff_timedPath (1, x)).mpr
    ⟨(0, x), rfl, .single ⟨.inr (), .jump h⟩⟩

-- The independent region predicate rules out mode 2 for all finite executions.
example (x : Point) : ¬ threeModes.Reachable (2, x) := by
  intro h
  exact (safeModes_inductive.mem_of_reachable threeModes h) rfl
