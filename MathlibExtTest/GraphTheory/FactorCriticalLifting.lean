/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.FactorCriticalLifting
import Mathlib.Tactic.FinCases

open SimpleGraph MathlibExt.Combinatorics.Matching MathlibExt.Combinatorics.Matching.GallaiEdmonds

namespace FactorCriticalLiftingTest

-- A triangle and one leaf: the boundary matching edge can only lift through vertex 2. In
-- particular, a representative chosen in advance (say, vertex 0) cannot always be used.
private abbrev V := Fin 4
private def G : SimpleGraph V where
  Adj x y := x ≠ y ∧ ((x ≠ 3 ∧ y ≠ 3) ∨ x = 2 ∨ y = 2)
  symm := ⟨by intro x y h; grind⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private instance : DecidableRel G.Adj := fun x y ↦
  inferInstanceAs (Decidable (x ≠ y ∧ ((x ≠ 3 ∧ y ≠ 3) ∨ x = 2 ∨ y = 2)))
private abbrev S := ({3}ᶜ : Set V)
private def tri : G.Walk 0 0 := .cons (by decide : G.Adj 0 1)
  (.cons (by decide : G.Adj 1 2) (.cons (by decide : G.Adj 2 0) .nil))

private theorem inside : IsFactorCritical (G.induce S) := by
  have hc : tri.IsCycle := Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    ⟨by simp [tri, Walk.cons_isPath_iff], by decide⟩
  have he : tri.toSubgraph.verts = S := by ext x; fin_cases x <;> simp [S, tri]
  exact he ▸ (factorCritical_of_odd_circuit tri hc (by decide)).2

private abbrev leaf : ↥(Sᶜ : Set V) := ⟨3, by simp [S]⟩
private abbrev pref : S := ⟨0, by decide⟩
private abbrev edge : (G.contractOutside Sᶜ).Adj (some leaf) none :=
  (contractOutside_adj_none ..).mpr ⟨2, by simp [S], by decide⟩
private noncomputable abbrev K := (G.contractOutside Sᶜ).subgraphOfAdj edge

private theorem sizeS : S.ncard = 3 := by
  have h := Set.ncard_compl_add_ncard ({3} : Set V)
  simp only [Set.ncard_singleton, Nat.card_fin] at h
  change S.ncard + 1 = 4 at h; omega

private theorem lifted : ∃ O I : G.Subgraph, O.edgeSet = {s(3, 2)} ∧ I.verts = S \ {2} ∧
    (O ⊔ I).IsMatching ∧ (O ⊔ I).edgeSet.ncard = 2 := by
  obtain ⟨b, O, I, _, _, _, he, hi, _, hm, hn⟩ :=
    lift_matching_of_factorCritical S pref inside K (Subgraph.IsMatching.subgraphOfAdj edge)
  rw [edgeSet_subgraphOfAdj, Set.image_singleton] at he
  change O.edgeSet = {s(3, (b : V))} at he
  have adj : G.Adj 3 b := O.edgeSet_subset (he.symm ▸ Set.mem_singleton _)
  have hb : (b : V) = 2 := by
    change (3 : V) ≠ b ∧ ((3 : V) ≠ 3 ∧ (b : V) ≠ 3 ∨ (3 : V) = 2 ∨ (b : V) = 2) at adj
    simpa using adj.2
  rw [hb] at he hi
  rw [edgeSet_subgraphOfAdj, Set.ncard_singleton, sizeS] at hn
  exact ⟨O, I, he, hi, hm, hn⟩

-- A two-edge lift exhausts the four vertices, so maximum cardinality descends to K.
example : IsMaximumMatching (G.contractOutside Sᶜ) K := by
  obtain ⟨O, I, _, _, hM, hc⟩ := lifted
  have max : IsMaximumMatching G (O ⊔ I) := by
    refine ⟨hM, ?_⟩
    intro N hN
    have count := matching_verts_ncard_eq G hN
    have bound := Set.ncard_le_ncard (Set.subset_univ N.verts)
    rw [Set.ncard_univ, Nat.card_fin] at bound
    change N.verts.ncard ≤ 4 at bound
    omega
  apply maximum_of_factorCritical_contraction S ⟨0, pref.property⟩ inside max
    (Subgraph.IsMatching.subgraphOfAdj edge)
  rw [hc, edgeSet_subgraphOfAdj, Set.ncard_singleton, sizeS]

-- With the contracted vertex unmatched we can prescribe any uncovered triangle vertex.
example : ∃ I : G.Subgraph, I.IsMatching ∧ I.verts = S \ {0} := by
  let E : (G.contractOutside Sᶜ).Subgraph := ⊥
  have hE : E.IsMatching := fun _ h ↦ False.elim h
  obtain ⟨b, O, I, hp, _, _, _, hi, hm, _, _⟩ :=
    lift_matching_of_factorCritical S pref inside E hE
  have hb := hp (by simp [E])
  rw [hb] at hi; exact ⟨I, hm, hi⟩

-- A one-vertex graph is a legitimate factor-critical graph. A disconnected odd-order graph
-- with three isolated vertices is not: cardinality alone is not enough.
example : IsFactorCritical (completeGraph (Fin 1)) := (factorCritical_odd_cycle_and_clique 0).2

example : ¬ IsFactorCritical (⊥ : SimpleGraph (Fin 3)) := by
  intro hf
  have reach := (factorCritical_connected_odd hf).1.preconnected 0 1
  exact (by decide : (0 : Fin 3) ≠ 1) (reachable_bot.mp reach)

-- Two triangles joined at their common vertex: contracting the first triangle gives a triangle.
-- The contraction theorem therefore handles deletion on either side of the joining vertex.
private def bow : SimpleGraph (Fin 5) where
  Adj x y := x ≠ y ∧ ((x ≤ 2 ∧ y ≤ 2) ∨ (2 ≤ x ∧ 2 ≤ y))
  symm := ⟨by intro x y h; grind⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private instance : DecidableRel bow.Adj := fun x y ↦
  inferInstanceAs (Decidable (x ≠ y ∧ ((x ≤ 2 ∧ y ≤ 2) ∨ (2 ≤ x ∧ 2 ≤ y))))
private abbrev A : Set (Fin 5) := {x | x ≤ 2}
private def leftTri : bow.Walk 0 0 := .cons (by decide : bow.Adj 0 1)
  (.cons (by decide : bow.Adj 1 2) (.cons (by decide : bow.Adj 2 0) .nil))

example : IsFactorCritical bow := by
  classical
  have hleft : leftTri.IsCycle := Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    ⟨by simp [leftTri, Walk.cons_isPath_iff], by decide⟩
  have he : leftTri.toSubgraph.verts = A := by
    ext x; fin_cases x <;> simp [leftTri, A]
  apply factorCritical_of_contraction A ⟨0, by decide⟩ (he ▸ (factorCritical_of_odd_circuit leftTri
    hleft (by decide)).2)
  let C := bow.contractOutside Aᶜ
  let x : ↥(Aᶜ : Set (Fin 5)) := ⟨3, by decide⟩
  let y : ↥(Aᶜ : Set (Fin 5)) := ⟨4, by decide⟩
  have inside_out (z : ↥(Aᶜ : Set (Fin 5))) (h : bow.Adj z 2) : C.Adj (some z) none :=
    (contractOutside_adj_none ..).mpr ⟨2, by simp [A], h⟩
  let c : C.Walk none none := .cons (inside_out x (by decide)).symm
    (.cons ((contractOutside_adj_some ..).mpr (by decide : bow.Adj x y))
      (.cons (inside_out y (by decide)) .nil))
  have hne : x ≠ y := by intro h; exact (by decide : (3 : Fin 5) ≠ 4) (congrArg Subtype.val h)
  have hc : c.IsCycle := Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    ⟨by simp [c, Walk.cons_isPath_iff, hne], le_rfl⟩
  have full : c.IsHamiltonianCycle := Walk.isHamiltonianCycle_iff_isCycle_and_forall_mem_support.mpr
    ⟨hc, by
      rintro (_ | ⟨z, hz⟩)
      · simp [c]
      · have hout : ¬ z ≤ 2 := hz
        fin_cases z <;> first | exact (hout (by decide)).elim | simp [c, x, y]⟩
  apply factorCritical_of_odd_hamiltonian full.isHamiltonian
  rw [Nat.card_eq_fintype_card, ← full.length_eq]
  exact ⟨1, rfl⟩

end FactorCriticalLiftingTest
