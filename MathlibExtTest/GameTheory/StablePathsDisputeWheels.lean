/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.StablePathsDisputeWheels
import Mathlib.Tactic

/-!
# Tests for stable paths problems without dispute wheels

* An instance whose only permitted routes are direct ones has no dispute wheel. It therefore has a
  unique stable assignment, runs of the best-response dynamics exist, and a fair run converges to
  the stable assignment.
* BAD GADGET has no stable assignment, and DISAGREE has exactly two; by the converse, DISAGREE has
  a dispute wheel.
-/

open SimpleGraph MathlibExt.GameTheory.StablePaths

namespace MathlibExtTest.GameTheory.StablePathsDisputeWheels

-- Direct routes only: vertex `1` permits only the edge to the destination `0`.
private def directPaths : Fin 2 → List (List (Fin 2)) := ![[[0]], [[1, 0]]]

private def direct : Instance (⊤ : SimpleGraph (Fin 2)) 0 :=
  Instance.ofLists directPaths (by decide) (by decide)

-- It has no dispute wheel: a splice has at least two edges, but every permitted route has at most
-- one.
private theorem direct_noWheel : ∀ (k : ℕ) [NeZero k], IsEmpty (DisputeWheel direct k) := by
  intro k _
  refine ⟨fun W => ?_⟩
  have hsupp : ((W.rim 0).append (W.spoke (0 + 1)).val).support ∈ directPaths (W.pivot 0) :=
    Instance.mem_ofLists_permitted.1 (W.splice_mem 0)
  have hshort : ∀ u : Fin 2, ∀ l ∈ directPaths u, l.length ≤ 2 := by decide
  have hle := hshort _ _ hsupp
  rw [Walk.length_support, Walk.length_append] at hle
  have := W.rim_pos 0
  have := W.spoke_pos (0 + 1)
  omega

-- It has exactly one stable assignment.
example : ∃ π, direct.IsStable π ∧ ∀ π', direct.IsStable π' → π' = π := by
  obtain ⟨π, hπ, huniq, -⟩ := (existsUnique_isStable_of_noDisputeWheel direct).1 direct_noWheel
  exact ⟨π, hπ, huniq⟩

-- From any initial assignment, the run that activates every vertex at every step exists and
-- equals the stable assignment from some time on.
example (π₀ : (u : Fin 2) → Option {p // p ∈ direct.permitted u}) :
    ∃ run : ℕ → (u : Fin 2) → Option {p // p ∈ direct.permitted u},
      run 0 = π₀ ∧ direct.IsRun (fun _ => Set.univ) run ∧
        ∃ π, direct.IsStable π ∧ ∃ T, ∀ t, T ≤ t → run t = π := by
  obtain ⟨run, h0, hrun⟩ := Instance.exists_isRun (I := direct) (fun _ => Set.univ) π₀
  obtain ⟨π, hπ, -, hconv⟩ := (existsUnique_isStable_of_noDisputeWheel direct).1 direct_noWheel
  obtain ⟨T, hT⟩ := hconv _ run hrun fun u T => ⟨T, le_rfl, Set.mem_univ u⟩
  exact ⟨run, h0, hrun, π, hπ, T, hT⟩

-- BAD GADGET has no stable assignment.
example : ∀ π, ¬ badGadget.IsStable π :=
  (existsUnique_isStable_of_noDisputeWheel direct).2.2.1.1

-- DISAGREE's two stable assignments give a dispute wheel, by the converse.
example : ∃ (k : ℕ) (_ : NeZero k), Nonempty (DisputeWheel disagree k) := by
  obtain ⟨π₁, π₂, h₁, h₂, hne, -⟩ := (existsUnique_isStable_of_noDisputeWheel disagree).2.2.2.1
  exact (existsUnique_isStable_of_noDisputeWheel disagree).2.1 π₁ π₂ h₁ h₂ hne

end MathlibExtTest.GameTheory.StablePathsDisputeWheels
