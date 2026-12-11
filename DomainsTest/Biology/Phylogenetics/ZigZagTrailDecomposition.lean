/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.ZigZagTrailDecomposition

/-! # The single-arc network has a unary root and a forced subdivision tree -/

open PhylogeneticNetwork

private def stem : Digraph Bool := ⟨fun u v => u = false ∧ v = true⟩

private def edge : stem.Arc := ⟨(false, true), rfl, rfl⟩

private theorem only_edge (e : stem.Arc) : e = edge :=
  Subtype.ext (Prod.ext e.property.1 e.property.2)

private theorem stem_binary : IsBinaryOn stem false {true} := by
  have hi₀ : stem.incoming false = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun e he => by
    rw [only_edge e] at he
    contradiction
  have ho₁ : stem.outgoing true = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun e he => by
    rw [only_edge e] at he
    contradiction
  have hi₁ : stem.incoming true = {edge} := Set.ext fun e => by
    rw [only_edge e]
    exact iff_of_true rfl rfl
  have ho₀ : stem.outgoing false = {edge} := Set.ext fun e => by
    rw [only_edge e]
    exact iff_of_true rfl rfl
  refine ⟨?_, by simp, by simp [hi₀, ho₀], ?_, ?_⟩
  · apply Digraph.isAcyclic_iff_wellFounded.mpr
    exact Subrelation.wf (fun {a b} (h : stem.Adj a b) =>
      show a.toNat < b.toNat by rw [h.1, h.2]; decide) (measure Bool.toNat).wf
  · rintro v (rfl : v = true)
    simp [hi₁, ho₁]
  · intro v h₁ h₂
    cases v <;> simp_all

private theorem stem_order (C : stem.zigZagGraph.ConnectedComponent) :
    Nonempty (TrailOrder stem C) := by
  have hm (e : stem.Arc) : e ∈ C.supp := by
    obtain ⟨t, ht⟩ := C.nonempty_supp
    rwa [(only_edge e).trans (only_edge t).symm]
  refine ⟨⟨.nFence [] edge, by simp [AlternatingSelections.Layout.arcs],
    fun e => iff_of_true (by simp [AlternatingSelections.Layout.arcs, only_edge e]) (hm e),
    ?_, ?_⟩⟩
  all_goals
    ext S
    change (∃ B ∈ [[edge]], {x | x ∈ B} = S) ↔ ∃ e ∈ C.supp, _ = S
    simp only [List.mem_singleton]
    constructor
    · rintro ⟨B, rfl, rfl⟩
      refine ⟨edge, hm edge, Set.ext fun x => ?_⟩
      rw [only_edge x]
      exact iff_of_true rfl (List.mem_singleton_self _)
    · rintro ⟨e, _, rfl⟩
      refine ⟨[edge], rfl, Set.ext fun x => ?_⟩
      rw [only_edge e, only_edge x]
      exact iff_of_true (List.mem_singleton_self _) rfl

example (S : Set stem.Arc) : IsSubdivisionTree stem false {true} S ↔ edge ∈ S := by
  rw [subdivisionTree_iff_admissible stem stem_binary]
  constructor
  · intro h
    obtain ⟨f, hf, _⟩ := (h edge).2
    exact only_edge f ▸ hf
  · intro hs e
    rw [only_edge e]
    exact ⟨⟨edge, ⟨hs, rfl⟩, fun f _ => only_edge f⟩, edge, hs, rfl⟩
