/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.ControlTheory.Hybrid.ClosedInvariantExecution

/-!
# Inductive regions for finite hybrid reachability

A region that contains the initial states and is closed under time steps and enabled jumps
contains every reachable state. It suffices to check the continuous condition on each
positive-duration arc separately: zero duration is stationary, and adjoining two arcs
preserves the condition at their shared state.

## References

* [S. Prajna and A. Jadbabaie, *Safety Verification of Hybrid Systems Using Barrier
  Certificates* (§3.2, Theorem 2, proof)][prajna2004barrier] for the separation of the
  continuous and discrete preservation obligations. Here preservation on each admissible
  arc is a hypothesis; no derivative condition for a barrier is asserted.
-/

public section

namespace ControlTheory.Hybrid.ClosedInvariantAutomaton

open Set
open scoped NNReal

variable {L E : Type*} {n : ℕ} [Finite L] [Finite E]
local notation "Point" => EuclideanSpace ℝ (Fin n)
local notation "State" => (L × EuclideanSpace ℝ (Fin n))
variable (H : ClosedInvariantAutomaton L E n)

/-- An inductive region contains the initial states and is preserved by every time step
and every enabled edge. It need not be topologically closed. -/
structure IsInductiveRegion (S : Set State) : Prop where
  /-- Every initial state belongs to the region, even for the empty execution. -/
  initial_subset : H.initial ⊆ S
  /-- Every time step from the region ends in the region. -/
  time_closed : ∀ {r s t}, H.TimeStep r s t → s ∈ S → t ∈ S
  /-- Every enabled jump from the region ends in the region. -/
  jump_closed : ∀ {e s t}, H.JumpStep e s t → s ∈ S → t ∈ S

/-- It suffices to prove time-step closure on individual positive-duration flow segments.
Stationary steps require no check; the segment condition composes at each join. -/
theorem isInductiveRegion_of_segments {S : Set State}
    (hInit : H.initial ⊆ S)
    (hSegment : ∀ (l : L) (r : ℝ≥0), 0 < r → ∀ x : ℝ → Point,
      ContinuousOn x (Icc 0 (r : ℝ)) →
      (∀ t ∈ Icc 0 (r : ℝ), x t ∈ H.invariant l) →
      (∀ t ∈ Ioo 0 (r : ℝ), ∃ v ∈ H.flow l (x t),
        HasDerivWithinAt x v (Icc 0 (r : ℝ)) t) →
      (l, x 0) ∈ S → (l, x r) ∈ S)
    (hJump : ∀ {e s t}, H.JumpStep e s t → s ∈ S → t ∈ S) :
    H.IsInductiveRegion S := by
  refine ⟨hInit, ?_, hJump⟩
  intro r s t ht
  induction ht with
  | stay => exact id
  | segment l r hr x hCont hInv hSolves => exact hSegment l r hr x hCont hInv hSolves
  | append _ _ ih₁ ih₂ => exact fun hs => ih₂ (ih₁ hs)

/-- Every state reachable by a finite execution lies in every inductive region. -/
theorem IsInductiveRegion.mem_of_reachable {S : Set State}
    (hS : H.IsInductiveRegion S) {t : State} (ht : H.Reachable t) : t ∈ S := by
  obtain ⟨s, hs, path⟩ := (H.reachable_iff_timedPath t).mp ht
  clear ht
  induction path with
  | refl => exact hS.initial_subset hs
  | tail _ step ih =>
    obtain ⟨_, transition⟩ := step
    cases transition with
    | time hTime => exact hS.time_closed hTime ih
    | jump hJump => exact hS.jump_closed hJump ih

/-- The set of states reachable by finite executions is itself an inductive region.
Together with `IsInductiveRegion.mem_of_reachable`, this gives its minimality. -/
theorem isInductiveRegion_reachable : H.IsInductiveRegion {s | H.Reachable s} := by
  refine ⟨?_, ?_, ?_⟩
  · intro s hs
    exact (H.reachable_iff_timedPath s).mpr ⟨s, hs, .refl⟩
  · intro r s t hTime hs
    obtain ⟨u, hu, path⟩ := (H.reachable_iff_timedPath s).mp hs
    exact (H.reachable_iff_timedPath t).mpr ⟨u, hu, path.tail ⟨.inl r, .time hTime⟩⟩
  · intro e s t hJump hs
    obtain ⟨u, hu, path⟩ := (H.reachable_iff_timedPath s).mp hs
    exact (H.reachable_iff_timedPath t).mpr ⟨u, hu, path.tail ⟨.inr e, .jump hJump⟩⟩

end ControlTheory.Hybrid.ClosedInvariantAutomaton
