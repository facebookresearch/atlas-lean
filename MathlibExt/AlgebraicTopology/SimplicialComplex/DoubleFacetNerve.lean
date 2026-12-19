/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SimplicialComplex.StrongCollapse
public import MathlibExt.Topology.TDA.RipsCech

/-!
# The second facet nerve as a full subcomplex obtained by strong collapse

## References

* J. A. Barmak and E. G. Minian,
  [*Strong homotopy types, nerves and collapses*](https://arxiv.org/pdf/0907.2954v1),
  Definition 3.1, p. 6, Proposition 3.4, pp. 7–8, and Lemma 3.6, p. 8.
-/

public noncomputable section

open Set Finset Function
open MathlibExt.Topology.TDA (nerve mem_nerve)

namespace AbstractSimplicialComplex

variable {V : Type*} (K : AbstractSimplicialComplex V)

instance [Finite V] : Finite K.FacetVertex := by
  let := Fintype.ofFinite V; unfold FacetVertex; infer_instance

/-- **The nerve of the maximal simplices of a complex.**
The vertices of the facet nerve are the nonempty maximal simplices. A nonempty finite
family is a face exactly when a single vertex belongs to every member of the family.

Source: J. A. Barmak and E. G. Minian,
[*Strong homotopy types, nerves and collapses*](https://arxiv.org/pdf/0907.2954v1),
Definition 3.1, p. 6, for finite complexes. The construction also applies to infinite ones. -/
def facetNerve : AbstractSimplicialComplex K.FacetVertex :=
  PreAbstractSimplicialComplex.toAbstractSimplicialComplex _
    (nerve (fun F : K.FacetVertex => (F.val : Set V))) (by
    intro F; obtain ⟨v, hv⟩ := (K.isRelLowerSet_faces F.property.1).1
    exact ⟨singleton_nonempty _, v, by simpa using hv⟩)

lemma mem_facetNerve {s : Finset K.FacetVertex} : s ∈ K.facetNerve ↔
    s.Nonempty ∧ ∃ v : V, ∀ F ∈ s, v ∈ F.val := Iff.rfl

private def rep (A : K.facetNerve.FacetVertex) : V :=
  ((K.mem_facetNerve.mp A.property.1).2).choose

private lemma rep_mem_iff (A : K.facetNerve.FacetVertex) (F : K.FacetVertex) :
    K.rep A ∈ F.val ↔ F ∈ A.val := by
  classical
  have common : ∀ G ∈ A.val, K.rep A ∈ G.val := ((K.mem_facetNerve.mp A.property.1).2).choose_spec
  refine ⟨fun hv => ?_, common F⟩
  have hs : insert F A.val ∈ K.facetNerve := K.mem_facetNerve.mpr
    ⟨insert_nonempty .., K.rep A, by simpa using And.intro hv common⟩
  have eq := A.property.2.2 (Or.inr hs) (Finset.subset_insert F A.val)
  exact eq ▸ mem_insert_self F A.val

/-- **Representatives of the vertices of the second facet nerve.**
Choose a common vertex of the original facets in each maximal intersecting family. This
gives an injection from the vertices of the second nerve to the original vertices.
The choice is not required to be unique.

Source: J. A. Barmak and E. G. Minian,
[*Strong homotopy types, nerves and collapses*](https://arxiv.org/pdf/0907.2954v1),
proof of Proposition 3.4, pp. 7–8. The injection itself needs no finiteness assumption. -/
def secondNerveEmbedding : K.facetNerve.FacetVertex ↪ V where
  toFun := K.rep
  inj' := by
    intro A B eq; apply Subtype.ext; ext F
    rw [← K.rep_mem_iff A, ← K.rep_mem_iff B, eq]

lemma embedding_mem_facet (A : K.facetNerve.FacetVertex) (F : K.FacetVertex) :
    K.secondNerveEmbedding A ∈ F.val ↔ F ∈ A.val := K.rep_mem_iff A F

/-- **The second facet nerve embeds as a full subcomplex of the original complex.**
A finite set of vertices of the second facet nerve is a face if and only if its chosen
representatives form a face of the original finite complex.

Source: J. A. Barmak and E. G. Minian,
[*Strong homotopy types, nerves and collapses*](https://arxiv.org/pdf/0907.2954v1),
Proposition 3.4 and its proof, pp. 7–8. -/
theorem mem_secondNerve_iff [Finite V] (t : Finset K.facetNerve.FacetVertex) :
    t ∈ K.facetNerve.facetNerve ↔ t.map K.secondNerveEmbedding ∈ K := by
  classical
  rw [mem_facetNerve]; constructor
  · rintro ⟨hne, F, hF⟩
    apply (K.isRelLowerSet_faces F.property.1).2 _ hne.map
    intro v hv; obtain ⟨A, ha, rfl⟩ := Finset.mem_map.mp hv
    exact (K.embedding_mem_facet A F).mpr (hF A ha)
  · intro ht; obtain ⟨F, hF⟩ := K.exists_facetVertex ht
    refine ⟨Finset.map_nonempty.mp (K.isRelLowerSet_faces ht).1, F, fun A ha => ?_⟩
    exact (K.embedding_mem_facet A F).mp (hF (Finset.mem_map.mpr ⟨_, ha, rfl⟩))

private lemma exists_family [Finite V] (v : V) : ∃ A : K.facetNerve.FacetVertex,
    ∀ F : K.FacetVertex, v ∈ F.val → F ∈ A.val := by
  classical
  let := Fintype.ofFinite K.FacetVertex
  let p := Finset.univ.filter (fun F : K.FacetVertex => v ∈ F.val)
  have non : p.Nonempty := by
    obtain ⟨F, hF⟩ := K.exists_facetVertex (K.singleton_mem v)
    exact ⟨F, by simpa [p] using hF (mem_singleton_self v)⟩
  have face : p ∈ K.facetNerve := K.mem_facetNerve.mpr ⟨non, v, by simp [p]⟩
  obtain ⟨A, hA⟩ := K.facetNerve.exists_facetVertex face
  exact ⟨A, fun F hv => hA (by simpa [p] using hv : F ∈ p)⟩

private lemma outside_dominated [Finite V] (v : V) (hv : v ∉ range K.secondNerveEmbedding) :
    ∃ w ∈ range K.secondNerveEmbedding, K.DominatedIn univ v w := by
  obtain ⟨A, hA⟩ := K.exists_family v
  exact ⟨_, ⟨A, rfl⟩, K.dominatedIn_univ_iff.mpr ⟨fun eq => hv ⟨A, eq.symm⟩,
    fun F h => (K.embedding_mem_facet A F).mpr (hA F h)⟩⟩

/-- **A finite simplicial complex strongly collapses to its second facet nerve.**
The image of the representative embedding carries the full second nerve, and the original
complex reduces to precisely that image by elementary deletions of dominated vertices.

Source: J. A. Barmak and E. G. Minian,
[*Strong homotopy types, nerves and collapses*](https://arxiv.org/pdf/0907.2954v1),
Proposition 3.4, pp. 7–8. -/
theorem strongCollapse_secondNerve [Finite V] :
    K.StrongCollapse univ (range K.secondNerveEmbedding) ∧
      ∀ t, t ∈ K.facetNerve.facetNerve ↔ t.map K.secondNerveEmbedding ∈ K :=
  ⟨K.strongCollapse_of_dominators _ _ (finite_univ) (subset_univ _)
    (fun v _ => K.outside_dominated v), K.mem_secondNerve_iff⟩

/-- **A retraction onto the second facet nerve respecting every original facet.**
For a finite simplicial complex, there is a simplicial map to its second facet nerve
which is a left inverse of the representative embedding. For each starting vertex, its
new representative lies in every original facet
that contained it. In particular each original simplex and its round-trip image together
span a simplex.

Source: J. A. Barmak and E. G. Minian,
[*Strong homotopy types, nerves and collapses*](https://arxiv.org/pdf/0907.2954v1),
proof of Proposition 3.4, pp. 7–8, for extending the family at a vertex. The single
retraction and its simultaneous facewise conclusion are derived here. -/
theorem exists_secondNerve_retraction [Finite V] [DecidableEq V]
    [DecidableEq K.facetNerve.FacetVertex] : ∃ r : V → K.facetNerve.FacetVertex,
    LeftInverse r K.secondNerveEmbedding ∧
      (∀ v (F : K.FacetVertex), v ∈ F.val → K.secondNerveEmbedding (r v) ∈ F.val) ∧
      ∀ s : Finset V, s ∈ K → s.image r ∈ K.facetNerve.facetNerve ∧
        s ∪ (s.image r).map K.secondNerveEmbedding ∈ K := by
  choose r hr using K.exists_family
  have keep (v : V) (F : K.FacetVertex) (hv : v ∈ F.val) :=
    (K.embedding_mem_facet _ F).mpr (hr v F hv)
  refine ⟨r, fun A => ?_, keep, fun s hs => ?_⟩
  · apply Subtype.ext; apply A.property.2.2 (Or.inr (r _).property.1)
    exact fun F hF => hr _ F ((K.embedding_mem_facet _ F).mpr hF)
  · obtain ⟨F, hF⟩ := K.exists_facetVertex hs
    have hne := (K.isRelLowerSet_faces hs).1
    have hsub : (s.image r).map K.secondNerveEmbedding ⊆ F.val := by
      intro x hx; obtain ⟨A, ha, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ha; exact keep _ _ (hF hv)
    exact ⟨(K.mem_secondNerve_iff _).mpr ((K.isRelLowerSet_faces F.property.1).2 hsub
      (hne.image _).map), (K.isRelLowerSet_faces F.property.1).2 (Finset.union_subset hF hsub)
        (hne.mono Finset.subset_union_left)⟩

/-- **Minimal complexes are exactly those isomorphic to their second facet nerve.**
A finite simplicial complex has no dominated vertex precisely when there is a bijection
from the vertices of its second facet nerve to its vertices which preserves and reflects
all simplices.

Source: J. A. Barmak and E. G. Minian,
[*Strong homotopy types, nerves and collapses*](https://arxiv.org/pdf/0907.2954v1),
Lemma 3.6, p. 8. -/
theorem minimal_iff_secondNerve_iso [Finite V] : (∀ v w, ¬ K.DominatedIn univ v w) ↔
    ∃ e : K.facetNerve.FacetVertex ≃ V,
      ∀ t, t ∈ K.facetNerve.facetNerve ↔ t.map e.toEmbedding ∈ K := by
  classical
  constructor
  · intro h
    have surj : Surjective K.secondNerveEmbedding := by
      intro v; by_contra hn; obtain ⟨w, _, hd⟩ := K.outside_dominated v hn; exact h v w hd
    exact ⟨Equiv.ofBijective _ ⟨K.secondNerveEmbedding.injective, surj⟩, K.mem_secondNerve_iff⟩
  · rintro ⟨e, _⟩ v w hd
    have onto := K.secondNerveEmbedding.injective.surjective_of_finite e
    obtain ⟨A, rfl⟩ := onto v; obtain ⟨B, rfl⟩ := onto w
    obtain ⟨ne, h⟩ := K.dominatedIn_univ_iff.mp hd
    have hsub : A.val ⊆ B.val := fun F hF => (K.embedding_mem_facet B F).mp
      (h F ((K.embedding_mem_facet A F).mpr hF))
    have eq : B = A := Subtype.ext (A.property.2.2 (Or.inr B.property.1) hsub)
    exact ne (congrArg _ eq.symm)

end AbstractSimplicialComplex
