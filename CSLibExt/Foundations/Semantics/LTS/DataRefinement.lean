/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Foundations.Semantics.LTS.ForwardRefinement

/-!
# Data refinement by forward simulation: the collected statement

Finite trace inclusion and the pointwise mapping of finite and infinite executions from initial
states, collected for a forward refinement map in one statement.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.LTS.ForwardRefinement

variable {C A Label : Type*} {concrete : LTS C Label} {abstract : LTS A Label}
  {concreteInit : Set C} {abstractInit : Set A} {invariant : Set C}

/-- **Data refinement by forward simulation.** Let `f` be a forward refinement map from
`concrete` to `abstract`: every concrete initial state lies in `invariant` and maps to an abstract
initial state, and every concrete step from a state in `invariant` ends in `invariant` and maps to
an abstract step with the same label. Then every finite trace from a concrete initial state,
including the empty trace, is a trace from an abstract initial state; every finite concrete
execution from an initial state stays in `invariant` and maps state by state to an abstract
execution from an abstract initial state with the same labels; and every infinite concrete
execution from an initial state stays in `invariant` and maps state by state to an abstract
execution from an abstract initial state with the same label at every position.

Source: M. Abadi and L. Lamport, *The existence of refinement mappings*, Theoretical Computer
Science 82(2):253–284 (1991), §1.2, conditions R1–R3 and Proposition 1, in the special case with
no internal or stuttering steps. -/
theorem dataRefinement
    (f : ForwardRefinement concrete abstract concreteInit abstractInit invariant) :
    concrete.tracesFrom concreteInit ⊆ abstract.tracesFrom abstractInit ∧
    (∀ {s t : C} {labels : List Label} {ss : List C} (hs : s ∈ concreteInit),
      concrete.Execution s labels t ss →
      ∃ (hss : ∀ x ∈ ss, x ∈ invariant) (ht : t ∈ invariant),
        f.mapState ⟨s, f.initial_mem s hs⟩ ∈ abstractInit ∧
        abstract.Execution (f.mapState ⟨s, f.initial_mem s hs⟩) labels (f.mapState ⟨t, ht⟩)
          (ss.pmap (fun x hx => f.mapState ⟨x, hx⟩) hss)) ∧
    (∀ {ss : ωSequence C} {labels : ωSequence Label}, ss 0 ∈ concreteInit →
      concrete.OmegaExecution ss labels →
      ∃ hss : ∀ i, ss i ∈ invariant,
        f.mapState ⟨ss 0, hss 0⟩ ∈ abstractInit ∧
          abstract.OmegaExecution (⟨fun i => f.mapState ⟨ss i, hss i⟩⟩ : ωSequence A) labels) := by
  refine ⟨f.tracesFrom_subset, fun {s t labels ss} hs h => ?_, fun hinit h =>
    f.map_initial_omegaExecution h hinit⟩
  obtain ⟨hss, ht, hmap⟩ := f.map_execution h (f.initial_mem s hs)
  exact ⟨hss, ht, f.initial_map s hs, hmap⟩

end Cslib.LTS.ForwardRefinement
