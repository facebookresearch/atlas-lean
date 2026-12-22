/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.CyclicalPedigree
public import MathlibExt.Probability.MarkovChain.ClosedClass

/-!
# Stationarity in a cyclical pedigree with an accessible closed component
-/

@[expose] public section

namespace Domains.Biology.PopulationGenetics.CyclicalPedigree.Pedigree

/-- A closed strongly connected component that is reachable from every vertex supports the
unique stationary distribution of the ancestral random walk. This is the deterministic
implication used in Blath, Kadow and Ortgiese (2014), Corollary 3.3. -/
theorem stationary_of_closed_component {n : ℕ} (p : Pedigree n) {S : Set (Fin n)}
    (hS : p.IsComponent S) (hclosed : p.IsClosed S)
    (hreach : ∀ v ∉ S, ∃ w ∈ S, Relation.ReflTransGen p.digraph.Adj v w) :
    ∃ π : Fin n → ℝ, p.IsStationary π ∧ (∀ v ∉ S, π v = 0) ∧
      ∀ ρ, p.IsStationary ρ → ρ = π := by
  have positive {i j : Fin n} (h : Relation.ReflTransGen p.digraph.Adj i j) :
      Relation.ReflTransGen (fun a b => 0 < p.transition a b) i j :=
    Relation.ReflTransGen.mono (fun _ _ => p.transition_pos_iff.mpr) _ _ h
  obtain ⟨v, rfl⟩ := hS
  have hc (i : Fin n) (hi : i ∈ p.component v) (j : Fin n) (hj : j ∉ p.component v) :
      p.transition i j = 0 := by
    have hne : ¬0 < p.transition i j := fun h => hj (hclosed hi (p.transition_pos_iff.mp h))
    exact le_antisymm (le_of_not_gt hne) (Matrix.nonneg_of_mem_rowStochastic
      p.transition_mem_rowStochastic)
  have hcomm (i : Fin n) (hi : i ∈ p.component v) (j : Fin n) (hj : j ∈ p.component v) :
      Relation.ReflTransGen (fun a b => 0 < p.transition a b) i j :=
    positive (hi.2.trans hj.1)
  have ha (i : Fin n) : ∃ j ∈ p.component v,
      Relation.ReflTransGen (fun a b => 0 < p.transition a b) i j := by
    by_cases hi : i ∈ p.component v
    · exact ⟨i, hi, .refl⟩
    · obtain ⟨j, hj, hij⟩ := hreach i hi
      exact ⟨j, hj, positive hij⟩
  obtain ⟨π, hπ, hsum, hs, hout, hu⟩ :=
    MathlibExt.Probability.FiniteMarkovChainConvergence.exists_unique_stationary_of_closed
      p.transition_mem_rowStochastic ⟨v, p.mem_component_self v⟩ hc hcomm ha
  exact ⟨π, ⟨hπ, hsum, hs⟩, hout, fun ρ hρ => hu ρ hρ.1 hρ.2.1 hρ.2.2⟩

end Domains.Biology.PopulationGenetics.CyclicalPedigree.Pedigree
