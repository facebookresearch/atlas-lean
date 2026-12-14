/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.EdgeSemigroup
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.Star

namespace EdgeSemigroupTest
open SimpleGraph SimpleGraph.EdgeSemigroup

-- Two vertex-disjoint triangles, joined only by the two-edge path 0–6–3.
private abbrev V := Fin 7
private def graph : SimpleGraph V := fromEdgeSet
  (↑({s(0, 1), s(1, 2), s(2, 0), s(3, 4), s(4, 5), s(5, 3), s(0, 6), s(6, 3)} :
    Finset (Sym2 V)) : Set (Sym2 V))
private instance : DecidableRel graph.Adj := by unfold graph; infer_instance
private def left : graph.Walk 0 0 := .cons (by decide : graph.Adj 0 1)
  (.cons (by decide : graph.Adj 1 2) (.cons (by decide : graph.Adj 2 0) .nil))
private def right : graph.Walk 3 3 := .cons (by decide : graph.Adj 3 4)
  (.cons (by decide : graph.Adj 4 5) (.cons (by decide : graph.Adj 5 3) .nil))
private def demand (v : V) : ℤ := if v = 6 then 0 else 1
private theorem exceptional : demand ∈ lattice graph ∧ 2 • demand ∈ monoid graph ∧
    demand ∉ monoid graph := by
  have eq : hole left right = demand := by
    funext v; revert v; decide +kernel
  rw [← eq]
  apply exceptional_pair (by decide +kernel : graph.Connected) left right
  · rw [Walk.isCycle_def, Walk.isTrail_def]
    refine ⟨by decide, ?_, by decide⟩; intro e; cases e
  · exact ⟨1, rfl⟩
  · rw [Walk.isCycle_def, Walk.isTrail_def]
    refine ⟨by decide, ?_, by decide⟩; intro e; cases e
  · exact ⟨1, rfl⟩
  · unfold List.Disjoint; decide +kernel
  · decide +kernel
example : demand ∈ saturation graph ∧ demand ∉ monoid graph :=
  ⟨mem_saturation_iff_double.mpr ⟨exceptional.1, exceptional.2.1⟩, exceptional.2.2⟩
example : check graph = false := by
  by_contra! h
  have cond : OddCycleCondition graph := (check_iff graph).mp (Bool.eq_true_of_not_eq_false h)
  have eq := (normal_iff (G := graph) (by decide +kernel)).mpr cond
  have inside := mem_saturation_iff_double.mpr ⟨exceptional.1, exceptional.2.1⟩
  exact exceptional.2.2 (show demand ∈ (monoid graph : Set (V → ℤ)) from eq ▸ inside)

-- Adding a direct joining edge repairs the obstruction: each triangle can match two of
-- its vertices internally and the joining edge matches the two remaining ones.
private abbrev repaired := graph ⊔ SimpleGraph.edge 0 3
example : demand ∈ monoid repaired := by
  have add {a b : V} (h : repaired.Adj a b) :
      Pi.single a (1 : ℤ) + Pi.single b 1 ∈ monoid repaired :=
    AddSubmonoid.subset_closure ⟨a, b, h, rfl⟩
  have e₁ := add (a := 1) (b := 2) (by decide +kernel)
  have e₂ := add (a := 4) (b := 5) (by decide +kernel)
  have e₃ := add (a := 0) (b := 3) (Or.inr ((edge_adj ..).mpr ⟨Or.inl ⟨rfl, rfl⟩, by decide⟩))
  have eq : (Pi.single (1 : V) (1 : ℤ) + Pi.single 2 1) +
      (Pi.single 4 1 + Pi.single 5 1) + (Pi.single 0 1 + Pi.single 3 1) = demand := by
    funext v; revert v; decide +kernel
  exact eq ▸ (monoid repaired).add_mem ((monoid repaired).add_mem e₁ e₂) e₃

-- The triangle is nonbipartite but still normal. A bipartite star also passes.
example : check (⊤ : SimpleGraph (Fin 3)) = true := by decide +kernel
example : check (starGraph (0 : Fin 4)) = true := by decide +kernel

-- Two triangles in separate components give odd demand in each component. Even total
-- demand over all six vertices is not enough for membership in the edge lattice.
private def islands : SimpleGraph (Fin 6) where
  Adj u v := u ≠ v ∧ (u.val < 3 ↔ v.val < 3)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩
private abbrev part : Finset (Fin 6) := {0, 1, 2}
private lemma component_even {x : Fin 6 → ℤ} (h : x ∈ lattice islands) :
    Even (∑ v ∈ part, x v) := by
  induction h using AddSubgroup.closure_induction with
  | mem x m =>
    obtain ⟨a, b, e, rfl⟩ := m
    have pairs : ∀ a b : Fin 6, (a ≠ b ∧ (a.val < 3 ↔ b.val < 3)) →
        Even (∑ v ∈ part, ((Pi.single a 1 + Pi.single b 1 : Fin 6 → ℤ) v)) := by decide +kernel
    exact pairs a b e
  | zero => simp
  | add x y _ _ hx hy => simpa [Finset.sum_add_distrib] using hx.add hy
  | neg x _ hx => simpa using hx.neg
example : (fun _ : Fin 6 => (1 : ℤ)) ∉ lattice islands := by
  intro h
  exact (by decide : ¬Even (∑ _v ∈ part, (1 : ℤ))) (component_even h)

end EdgeSemigroupTest
