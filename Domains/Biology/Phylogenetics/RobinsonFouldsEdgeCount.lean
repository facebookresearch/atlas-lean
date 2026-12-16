/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.RobinsonFouldsEdgeKeys
import Mathlib.Data.List.Count
import Mathlib.Data.List.FinRange

/-!
# A simple edge list counts the original graph's edges once each

The verifier may use the count of decoded edge-list entries after checking
`SimpleEdgeList`. This gives the exact `edgeFinset.card` required by the parent
rank characterization, without enumerating a second adjacency table.
-/

@[expose] public section

namespace WantedExt.Biology.RobinsonFouldsMulTreesWanted

private def listedEndpoints (t : TreeCode) (h : SimpleEdgeList t) (i : Fin t.2.length) :
    Fin t.1.length × Fin t.1.length :=
  let e := t.2.get i
  let hb := h.2 e (List.get_mem _ _)
  (⟨e.1, hb.1⟩, ⟨e.2, hb.2.1⟩)

private theorem listedEndpoints_adj (t : TreeCode) (h : SimpleEdgeList t) (i : Fin t.2.length) :
    (graph t).Adj (listedEndpoints t h i).1 (listedEndpoints t h i).2 := by
  change (SimpleGraph.fromRel (fun a b : Fin t.1.length => (a.val, b.val) ∈ t.2)).Adj _ _
  rw [SimpleGraph.fromRel_adj]
  refine ⟨?_, Or.inl ?_⟩
  · intro he
    exact (h.2 (t.2.get i) (List.get_mem _ _)).2.2.1 (congrArg Fin.val he)
  · change t.2.get i ∈ t.2
    exact List.get_mem _ _

private def listedEdge (t : TreeCode) (h : SimpleEdgeList t) (i : Fin t.2.length) :
    (graph t).edgeSet :=
  ⟨s((listedEndpoints t h i).1, (listedEndpoints t h i).2), listedEndpoints_adj t h i⟩

private theorem listedEdge_eq_of_pair (t : TreeCode) (h : SimpleEdgeList t)
    (i : Fin t.2.length) (u v : Fin t.1.length) (he : t.2.get i = (u.val, v.val)) :
    (listedEdge t h i).val = s(u, v) := by
  have hu : (listedEndpoints t h i).1 = u := Fin.ext (congrArg Prod.fst he)
  have hv : (listedEndpoints t h i).2 = v := Fin.ext (congrArg Prod.snd he)
  change s((listedEndpoints t h i).1, (listedEndpoints t h i).2) = s(u, v)
  rw [hu, hv]

private theorem listedEdge_bijective (t : TreeCode) (h : SimpleEdgeList t) :
    Function.Bijective (listedEdge t h) := by
  classical
  let f := listedEdge t h
  change Function.Bijective f
  constructor
  · intro i j he
    have h' : s((listedEndpoints t h i).1, (listedEndpoints t h i).2) =
        s((listedEndpoints t h j).1, (listedEndpoints t h j).2) := congrArg Subtype.val he
    rcases Sym2.eq_iff.mp h' with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · apply h.1.injective_get
      exact Prod.ext (congrArg Fin.val h₁) (congrArg Fin.val h₂)
    · have hr : (t.2.get i).swap = t.2.get j :=
        Prod.ext (congrArg Fin.val h₂) (congrArg Fin.val h₁)
      have hs : (t.2.get i).swap ∈ t.2 := by
        rw [hr]
        exact List.get_mem _ _
      exact ((h.2 (t.2.get i) (List.get_mem _ _)).2.2.2 hs).elim
  · rintro ⟨e, he⟩
    obtain ⟨u, v⟩ := e
    change (SimpleGraph.fromRel (fun a b : Fin t.1.length => (a.val, b.val) ∈ t.2)).Adj u v at he
    rw [SimpleGraph.fromRel_adj] at he
    rcases he.2 with hd | hd
    · obtain ⟨i, hi⟩ := List.mem_iff_get.mp hd
      exact ⟨i, Subtype.ext (listedEdge_eq_of_pair t h i u v hi)⟩
    · obtain ⟨i, hi⟩ := List.mem_iff_get.mp hd
      exact ⟨i, Subtype.ext ((listedEdge_eq_of_pair t h i v u hi).trans Sym2.eq_swap)⟩

/-- **The explicit edge-list length equals the graph's undirected edge count.**

Source: derived here. -/
theorem card_edgeFinset_eq_length_of_simple (t : TreeCode) (h : SimpleEdgeList t) :
    (graph t).edgeFinset.card = t.2.length := by
  classical
  have hc := Nat.card_congr (Equiv.ofBijective (listedEdge t h) (listedEdge_bijective t h))
  rw [SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card, ← hc, Nat.card_fin]

private theorem count_incident_eq_count_endpoints (es : List (ℕ × ℕ)) (u : ℕ)
    (hn : ∀ e ∈ es, e.1 ≠ e.2) :
    es.countP (fun e => e.1 == u || e.2 == u) =
      ((es.map Prod.fst) ++ (es.map Prod.snd)).count u := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have hne : e.1 ≠ e.2 := hn e List.mem_cons_self
    have htail := ih (fun f hf => hn f (List.mem_cons_of_mem e hf))
    rw [List.count_append] at htail ⊢
    simp only [List.countP_cons, List.map_cons, List.count_cons]
    cases h₁ : e.1 == u <;> cases h₂ : e.2 == u
    · simpa only [Bool.false_or, Bool.false_eq_true, ite_false, Nat.add_zero] using htail
    · simp only [Bool.false_or, ite_true, Bool.false_eq_true, ite_false, Nat.add_zero]
      omega
    · simp only [Bool.true_or, ite_true, Bool.false_eq_true, ite_false, Nat.add_zero]
      omega
    · exact (hne ((beq_iff_eq.mp h₁).trans (beq_iff_eq.mp h₂).symm)).elim

/-- **The explicit endpoint list counts the exact degree of each original vertex.** Each
nonloop incident edge contributes its vertex once, in either orientation.

Source: derived here. -/
theorem degree_eq_count_explicitEndpoints (t : TreeCode) (h : SimpleEdgeList t)
    (u : Fin t.1.length) :
    (graph t).degree u = ((t.2.map Prod.fst) ++ (t.2.map Prod.snd)).count u.val := by
  classical
  let p (e : ℕ × ℕ) : Bool := e.1 == u.val || e.2 == u.val
  let q (i : Fin t.2.length) := p (t.2.get i) = true
  let f := Equiv.ofBijective (listedEdge t h) (listedEdge_bijective t h)
  have hf (i : Fin t.2.length) : q i ↔ u ∈ (f i).val := by
    change ((t.2.get i).1 == u.val || (t.2.get i).2 == u.val) = true ↔
      u ∈ s((listedEndpoints t h i).1, (listedEndpoints t h i).2)
    simp only [Bool.or_eq_true, beq_iff_eq, Sym2.mem_iff, Fin.ext_iff, listedEndpoints]
    exact or_congr eq_comm eq_comm
  let e : {b : (graph t).edgeSet // u ∈ b.val} ≃ (graph t).incidenceSet u :=
    { toFun := fun b => ⟨b.1.1, b.1.2, b.2⟩
      invFun := fun b => ⟨⟨b.1, b.2.1⟩, b.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hcard : (graph t).degree u = Fintype.card {i : Fin t.2.length // q i} :=
    ((graph t).card_incidenceSet_eq_degree u).symm.trans
      (Fintype.card_congr ((f.subtypeEquiv hf).trans e)).symm
  let xs := List.finRange t.2.length
  have hset : ((xs.filter (p ∘ t.2.get)).toFinset) = Finset.univ.filter q := by
    ext i
    simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, Finset.mem_filter,
      Finset.mem_univ, true_and, Function.comp_apply, q, xs]
  have hfiltered := Fintype.card_subtype q
  rw [← hset, List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)] at hfiltered
  have hget : xs.map t.2.get = t.2 := List.ofFn_eq_map.symm.trans (List.ofFn_get _)
  calc
    (graph t).degree u = Fintype.card {i : Fin t.2.length // q i} := hcard
    _ = (xs.filter (p ∘ t.2.get)).length := hfiltered
    _ = xs.countP (p ∘ t.2.get) := List.countP_eq_length_filter.symm
    _ = t.2.countP p := by rw [← List.countP_map, hget]
    _ = _ := count_incident_eq_count_endpoints t.2 u.val (fun e he => (h.2 e he).2.2.1)

end WantedExt.Biology.RobinsonFouldsMulTreesWanted
