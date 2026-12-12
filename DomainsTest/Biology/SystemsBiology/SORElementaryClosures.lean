/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.SystemsBiology.SORElementaryClosures

/-!
# Boundary tests for organizational reaction sets

Two separate compartments can realize both one-species loops without enabling a reaction
requiring both species. Without an inflow the empty reaction set is realizable as well.
-/

namespace DomainsTest.Biology.OrganizationalReactions

open Biology.OrganizationalReactions MathlibExt.Biology.Dynamics.ComplexBalanced
open WantedExt.Biology.ChemicalOrganizationCyclesWanted

private def inputs : Option Bool → Bool → ℕ
  | none, _ => 1
  | some t, s => if t = s then 1 else 0

private def network : ReactionNetwork Bool (Option Bool) := ⟨inputs, inputs⟩

private theorem closed (A : Finset Bool) : IsClosed network A := by
  intro r hr
  exact (Finset.mem_filter.1 hr).2

private theorem own_erc (t : Bool) :
    elementaryReactionClosure network (some t) = {some t} := by
  have h : (speciesClosure network).IsClosed (Support network (some t)) := closed _
  rw [elementaryReactionClosure, h.closure_eq]
  cases t <;> decide

private def separate : Finset (Option Bool) := {some false, some true}

private theorem no_inflows (r : Option Bool) : Support network r ≠ ∅ := by
  cases r with
  | none => decide
  | some t => cases t <;> decide

example : IsOrganizationalReactionSet network separate := by
  apply (isOrganizationalReactionSet_iff _ _).2
  refine ⟨fun r => if r ∈ separate then 1 else 0, ?_, ?_, ?_, ?_⟩
  · simp [Nondepleting, network]
  · intro r
    by_cases h : r ∈ separate <;> simp [h]
  · simp [separate, own_erc]
  · intro r h
    exact (no_inflows r h).elim

-- The reaction requiring both species is enabled on the union but not in either compartment.
example : (none : Option Bool) ∈ ReactionsOn network ({false} ∪ {true}) ∧
    none ∉ ReactionsOn network {false} ∧ none ∉ ReactionsOn network {true} := by decide

example : IsOrganizationalReactionSet network ∅ := by
  apply (isOrganizationalReactionSet_iff _ _).2
  refine ⟨0, by simp [Nondepleting], by simp, by simp, fun r h => (no_inflows r h).elim⟩

private def cycleNetwork : ReactionNetwork Bool Bool :=
  ⟨fun r s => if r = s then 1 else 0, fun r s => if !r = s then 1 else 0⟩

-- In the cycle a → b → a, the second reaction is enabled by closure but not by the seed.
example : true ∉ ReactionsOn cycleNetwork (Support cycleNetwork false) ∧
    true ∈ elementaryReactionClosure cycleNetwork false := by
  refine ⟨by decide, ?_⟩
  let A := speciesClosure cycleNetwork (Support cycleNetwork false)
  have hc : IsClosed cycleNetwork A := (speciesClosure cycleNetwork).isClosed_closure _
  have hfirst : false ∈ ReactionsOn cycleNetwork A :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, (speciesClosure cycleNetwork).le_closure _⟩
  have heq : Support cycleNetwork true = Products cycleNetwork false := by decide
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, heq.symm ▸ hc false hfirst⟩

end DomainsTest.Biology.OrganizationalReactions
