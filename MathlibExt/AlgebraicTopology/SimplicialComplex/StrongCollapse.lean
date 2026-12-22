/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SimplicialComplex.Pseudomanifold
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Order.Preorder.Finite

/-!
# Dominated vertex deletions in full subcomplexes

## References

* J. A. Barmak and E. G. Minian,
  [*Strong homotopy types, nerves and collapses*](https://arxiv.org/pdf/0907.2954v1),
  Definition 2.1, Remark 2.2, p. 3, and Lemma 3.3, p. 7.
-/

public noncomputable section

open Set Finset Relation

namespace AbstractSimplicialComplex

variable {V : Type*} (K : AbstractSimplicialComplex V)

/-- **Vertices of the facet nerve are nonempty maximal simplices.**
A vertex indexing the facet nerve is a nonempty simplex maximal under inclusion. In
particular the complex on an empty vertex set has no facet-nerve vertices.

Source: J. A. Barmak and E. G. Minian,
[*Strong homotopy types, nerves and collapses*](https://arxiv.org/pdf/0907.2954v1),
Definition 3.1, p. 6. The convention here uses nonempty simplices. -/
abbrev FacetVertex := {F : Finset V // F ∈ K ∧ K.toPreAbstractSimplicialComplex.IsFacet F}

lemma exists_facetVertex [Finite V] {s : Finset V} (hs : s ∈ K) :
    ∃ F : K.FacetVertex, s ⊆ F.val := by
  let := Fintype.ofFinite V
  obtain ⟨F, hsub, hm⟩ := Finite.exists_le_maximal (p := fun t : Finset V => t ∈ K) hs
  refine ⟨⟨F, hm.1, Or.inr hm.1, ?_⟩, hsub⟩
  rintro t (rfl | ht) hFt
  · exact (Finset.empty_subset F).antisymm hFt
  · exact (hm.2 ht hFt).antisymm hFt

/-- **Domination of a vertex in a full subcomplex.**
A vertex is dominated by another if the vertices are distinct, both are retained, and
every retained face containing the first can be enlarged by adjoining the second.

Source: J. A. Barmak and E. G. Minian,
[*Strong homotopy types, nerves and collapses*](https://arxiv.org/pdf/0907.2954v1),
Definition 2.1 and Remark 2.2, p. 3, for finite complexes. The facewise criterion is
used here also for arbitrary vertex sets. -/
@[expose] def DominatedIn (S : Set V) (v w : V) : Prop :=
  v ∈ S ∧ w ∈ S ∧ v ≠ w ∧ ∀ s : Finset V, s ∈ K → ↑s ⊆ S → v ∈ s →
    ∃ t : Finset V, t ∈ K ∧ s ⊆ t ∧ w ∈ t

lemma dominatedIn_iff_insert [DecidableEq V] {S : Set V} {v w : V} : K.DominatedIn S v w ↔
    v ∈ S ∧ w ∈ S ∧ v ≠ w ∧ ∀ s : Finset V, s ∈ K → ↑s ⊆ S → v ∈ s → insert w s ∈ K := by
  refine ⟨fun ⟨hv, hw, ne, d⟩ => ⟨hv, hw, ne, ?_⟩, fun ⟨hv, hw, ne, d⟩ => ⟨hv, hw, ne, ?_⟩⟩
  · intro s hs sub h; obtain ⟨t, ht, hst, hwt⟩ := d s hs sub h
    exact (K.isRelLowerSet_faces ht).2 (Finset.insert_subset hwt hst) (insert_nonempty ..)
  · intro s hs sub h; exact ⟨_, d s hs sub h, Finset.subset_insert .., Finset.mem_insert_self ..⟩

/-- **A vertex is dominated exactly when all its facets contain the dominator.**
In a finite complex, a distinct vertex dominates a given vertex precisely when it lies
in every maximal simplex containing the given vertex.

Source: J. A. Barmak and E. G. Minian,
[*Strong homotopy types, nerves and collapses*](https://arxiv.org/pdf/0907.2954v1),
Remark 2.2, p. 3. -/
theorem dominatedIn_univ_iff [Finite V] {v w : V} : K.DominatedIn univ v w ↔
    v ≠ w ∧ ∀ F : K.FacetVertex, v ∈ F.val → w ∈ F.val := by
  classical
  constructor
  · rintro ⟨_, _, ne, h⟩; refine ⟨ne, fun F hv => ?_⟩
    obtain ⟨t, ht, sub, hw⟩ := h F.val F.property.1 (subset_univ _) hv
    exact F.property.2.2 (Or.inr ht) sub ▸ hw
  · rintro ⟨ne, h⟩; refine ⟨mem_univ _, mem_univ _, ne, ?_⟩; intro s hs _ hv
    obtain ⟨F, hF⟩ := K.exists_facetVertex hs
    exact ⟨F.val, F.property.1, hF, h F (hF hv)⟩

/-- **A vertex deletion is dominated exactly when its link has a cone vertex.**
For distinct vertices, the second dominates the first precisely when the second is a
vertex of the first vertex's link and can be adjoined to every face of that link.
The requirement that the apex belongs to the link also covers isolated vertices.

Source: J. A. Barmak and E. G. Minian,
[*Strong homotopy types, nerves and collapses*](https://arxiv.org/pdf/0907.2954v1),
Definition 2.1 and Remark 2.2, p. 3, for finite complexes. The equivalence between the
link and facewise conditions holds without finiteness. -/
theorem dominatedIn_iff_link_cone [DecidableEq V] (v w : V) : K.DominatedIn univ v w ↔
    v ≠ w ∧ {w} ∈ K.link {v} ∧ ∀ s ∈ K.link {v}, insert w s ∈ K.link {v} := by
  rw [dominatedIn_iff_insert]; constructor
  · rintro ⟨_, _, ne, h⟩
    refine ⟨ne, ⟨singleton_nonempty _, by simpa using ne.symm, ?_⟩, ?_⟩
    · change {w} ∪ {v} ∈ K
      simpa using h {v} (K.singleton_mem _) (subset_univ _) (mem_singleton_self _)
    · intro s hs
      obtain ⟨_, hd, hface⟩ := PreAbstractSimplicialComplex.mem_link_iff.mp hs
      refine ⟨insert_nonempty .., Finset.disjoint_insert_left.mpr ⟨by simpa using ne.symm, hd⟩, ?_⟩
      rw [Finset.insert_union]; exact h _ hface (subset_univ _) (by simp)
  · rintro ⟨ne, apex, cone⟩; refine ⟨mem_univ _, mem_univ _, ne, ?_⟩; intro s hs _ hv
    have back : s.erase v ∪ {v} = s := by simp [Finset.union_singleton, hv]
    by_cases hn : (s.erase v).Nonempty
    · have face : s.erase v ∈ K.link {v} :=
        ⟨hn, by simp, back.symm ▸ hs⟩
      have hint := (PreAbstractSimplicialComplex.mem_link_iff.mp (cone _ face)).2.2
      rwa [Finset.insert_union, back] at hint
    · have he := Finset.not_nonempty_iff_eq_empty.mp hn
      have eq : {v} = s := by simpa [he] using back
      have pair : {w} ∪ {v} ∈ K := (PreAbstractSimplicialComplex.mem_link_iff.mp apex).2.2
      simpa only [← eq, Finset.singleton_union] using pair

-- Domination persists when deleting other vertices, provided both witnesses survive.
lemma DominatedIn.restrict {K : AbstractSimplicialComplex V} {S T : Set V} {v w : V}
    (h : K.DominatedIn S v w) (hTS : T ⊆ S) (hv : v ∈ T) (hw : w ∈ T) : K.DominatedIn T v w :=
  ⟨hv, hw, h.2.2.1, fun s hs hT => h.2.2.2 s hs (hT.trans hTS)⟩

/-- **An elementary strong collapse deletes one dominated vertex.**
From the full subcomplex on a set of vertices, remove one dominated vertex, retaining
the vertex that dominates it. All faces supported on the remaining vertices are retained.

Source: J. A. Barmak and E. G. Minian,
[*Strong homotopy types, nerves and collapses*](https://arxiv.org/pdf/0907.2954v1),
Definition 2.1 and Remark 2.2, p. 3, for finite complexes. The deletion is defined here
also for full subcomplexes on arbitrary vertex sets. -/
@[expose] def StrongStep (S T : Set V) : Prop :=
  ∃ v w, K.DominatedIn S v w ∧ T = S \ {v}

/-- **A strong collapse of full subcomplexes is a sequence of dominated deletions.**
There is a strong collapse from one full subcomplex to another when one can obtain the
second by finitely many single dominated vertex deletions; the empty sequence is allowed.

Source: J. A. Barmak and E. G. Minian,
[*Strong homotopy types, nerves and collapses*](https://arxiv.org/pdf/0907.2954v1),
Definition 2.1, p. 3, for finite complexes. The finite sequence here may also start
in a full subcomplex with infinitely many vertices. -/
abbrev StrongCollapse := ReflTransGen K.StrongStep

/-- **Deleting vertices dominated by vertices of a retained full subcomplex.**
Let $T \subseteq S$ be vertex sets of a simplicial complex, with $S$ finite. If each
vertex of $S \setminus T$ is dominated in the full subcomplex on $S$ by a vertex of $T$,
that subcomplex strongly collapses to the full subcomplex on $T$. The ambient complex
need not be finite.

Source: J. A. Barmak and E. G. Minian,
[*Strong homotopy types, nerves and collapses*](https://arxiv.org/pdf/0907.2954v1),
Lemma 3.3, p. 7; the ambient full subcomplex formulation is used here. -/
theorem strongCollapse_of_dominators (S T : Set V) (hS : S.Finite) (hT : T ⊆ S)
    (dom : ∀ v ∈ S, v ∉ T → ∃ w ∈ T, K.DominatedIn S v w) : K.StrongCollapse S T := by
  by_cases he : S ⊆ T
  · rw [he.antisymm hT]
  obtain ⟨v, hv, hvT⟩ := Set.not_subset.mp he
  obtain ⟨w, hw, hd⟩ := dom v hv hvT
  let U := S \ {v}
  have hU : U ⊂ S := ⟨Set.sdiff_subset, fun e => (e hv).2 rfl⟩
  have hkeep : T ⊆ U := fun x hx => ⟨hT hx, fun e => hvT (e ▸ hx)⟩
  apply ReflTransGen.head (show K.StrongStep S U from ⟨v, w, hd, rfl⟩)
  apply strongCollapse_of_dominators U T (hS.subset hU.le) hkeep
  intro x hx hxT; obtain ⟨y, hy, hd'⟩ := dom x hx.1 hxT
  exact ⟨y, hy, hd'.restrict hU.le hx (hkeep hy)⟩
termination_by S.ncard
decreasing_by exact Set.ncard_lt_ncard hU hS

end AbstractSimplicialComplex
