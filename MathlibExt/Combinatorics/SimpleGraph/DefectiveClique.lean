/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Set.Card

/-!
# Common neighbors in defective cliques

The proof of Lemma 4.1 of Lijun Chang, *Maximum Defective Clique Computation: Improved Time
Complexities and Practical Performance* (arXiv:2403.07561v1), is promoted from this repository's
FormalizedPapers formalization in `FormalizedPapers.Combinatorics.Chang2024.DefectiveClique.Main`.
-/

namespace SimpleGraph

/-- If the subgraph induced by `S` is missing at most `k` edges and `S` has at least
`k + 2` vertices, then any two distinct nonadjacent vertices in `S` have a common neighbor in
`S`. The missing edges are the edges of the complement induced by `S`. -/
public theorem exists_mem_commonNeighbors_of_ncard_edgeSet_compl_induce_le {V : Type*}
    (G : SimpleGraph V) {S : Finset V} {k : ℕ}
    (hmissing : (Gᶜ.induce (S : Set V)).edgeSet.ncard ≤ k) (hsize : k + 2 ≤ S.card)
    {u v : V} (hu : u ∈ S) (hv : v ∈ S) (hcompl : Gᶜ.Adj u v) :
    ∃ w ∈ S, w ∈ G.commonNeighbors u v := by
  classical
  by_contra hcommon
  obtain ⟨hne, huv⟩ := (G.compl_adj u v).mp hcompl
  let u' : (S : Set V) := ⟨u, hu⟩
  let v' : (S : Set V) := ⟨v, hv⟩
  have hne' : u' ≠ v' := fun h ↦ hne (congrArg Subtype.val h)
  let D : Set (S : Set V) := {u'}ᶜ
  -- Assign every vertex other than u' a missing edge incident to u' or v'.
  let f (w : (S : Set V)) : Sym2 (S : Set V) :=
    if G.Adj u w then s(v', w) else s(u', w)
  have hfmem (w : (S : Set V)) (hw : w ∈ D) :
      f w ∈ (Gᶜ.induce (S : Set V)).edgeSet := by
    by_cases huw : G.Adj u w
    · have hvw : ¬ G.Adj v w := fun h ↦ hcommon ⟨w, w.property, ⟨huw, h⟩⟩
      have hne_vw : v ≠ (w : V) := fun h ↦ huv (h ▸ huw)
      simpa only [f, ite_eq_left huw, mem_edgeSet, induce_adj, compl_adj] using And.intro hne_vw hvw
    · have hne_uw : u ≠ (w : V) := fun h ↦ hw (Subtype.ext h.symm)
      simpa only [f, ite_eq_right huw, mem_edgeSet, induce_adj, compl_adj]
        using And.intro hne_uw huw
  have hf_inj : Set.InjOn f D := by
    intro a ha b hb hab
    have ha' : a ≠ u' := ha
    have hb' : b ≠ u' := hb
    by_cases hua : G.Adj u a <;> by_cases hub : G.Adj u b
    · simpa only [f, ite_eq_left hua, ite_eq_left hub, Sym2.congr_right] using hab
    · simp [f, hua, hub, hne'.symm, ha'] at hab
    · simp [f, hua, hub, hne', hb'.symm] at hab
    · simpa only [f, ite_eq_right hua, ite_eq_right hub, Sym2.congr_right] using hab
  have hcount := Set.ncard_le_ncard_of_injOn f hfmem hf_inj (Set.toFinite _)
  have hD : D.ncard = S.card - 1 := by
    rw [Set.ncard_compl, Set.ncard_singleton, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  omega

end SimpleGraph
