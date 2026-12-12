/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SimplicialComplex.SingularComparisonChainMap
public import MathlibExt.AlgebraicTopology.SingularHomology.Excision.Excision
public import MathlibExt.AlgebraicTopology.SingularHomology.Reduced
public import MathlibExt.AlgebraicTopology.SingularHomology.RelativeHomology
public import MathlibExt.Analysis.Convex.SimplicialComplex.StarDeformation
public import MathlibExt.AlgebraicTopology.SingularHomology.HomotopyQuasiIso
public import Mathlib.Algebra.Homology.HomologySequenceLemmas

/-!
# Excision for a facet of a geometric simplicial complex

Let `L` be a geometric simplicial complex with finitely many faces in a real normed space and `σ`
a facet of `L`, with barycenter `b`. Removing `σ` gives the subcomplex `L.awayFrom σ`, and the
closed simplex `simplexClosure L σ` has the subcomplex `(simplexClosure L σ).awayFrom σ` of its
proper faces. The inclusion of pairs `(|σ|, |∂σ|) → (|L|, |L.awayFrom σ|)` induces a
quasi-isomorphism of rational relative singular chain complexes (`quasiIso_facetPairHom`).

The proof compares both pairs with `(|L|, |L| \ {b})`: the space of the subcomplex is a
deformation retract of the punctured space (`awayFromHomotopyEquiv`), and excising the outside of
`|σ|`, whose closure stays away from `b`, identifies `(|σ|, |σ| \ {b})` with `(|L|, |L| \ {b})`.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Chapter 2 (excision and the
  comparison of simplicial and singular homology).
-/

@[expose] public section

open Finset CategoryTheory Limits Simplicial
open MathlibExt.Combinatorics.RationalSimplicialHomologyShared
open _root_.AlgebraicTopology

namespace MathlibExt.AlgebraicTopology.SimplicialComplex

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The underlying space of a subcomplex is contained in that of the complex. -/
theorem _root_.Geometry.SimplicialComplex.space_subset_of_faces_subset {L₀ L :
    Geometry.SimplicialComplex ℝ E} (h : L₀.faces ⊆ L.faces) :
    L₀.space ⊆ L.space := fun x hx => by
  obtain ⟨s, hs, hx⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hx
  exact Geometry.SimplicialComplex.mem_space_iff.2 ⟨s, h hs, hx⟩

/-- **Pair of a subcomplex.** For a subcomplex $L_0$ of $L$ (faces of $L_0$ are faces of $L$), the
topological pair $(|L|, |L_0|)$ given by the inclusion of underlying spaces. -/
noncomputable def spacePair {L₀ L : Geometry.SimplicialComplex ℝ E} (h : L₀.faces ⊆ L.faces) :
    TopPair.{0} :=
  TopPair.of (spaceInclusion h) (Topology.IsEmbedding.inclusion
      (Geometry.SimplicialComplex.space_subset_of_faces_subset h))

variable {ι : E → ℕ} {p : ℕ → E}

/-- **Closed simplex of a face.** For a face $\sigma$ of a geometric simplicial complex $L$, the
subcomplex of $L$ whose faces are the nonempty subsets of $\sigma$. -/
def simplexClosure (L : Geometry.SimplicialComplex ℝ E) {σ : Finset E} (hσ : σ ∈ L.faces) :
    Geometry.SimplicialComplex ℝ E where
  faces := {t | t.Nonempty ∧ t ⊆ σ}
  isRelLowerSet_faces := fun _ ht => ⟨ht.1, fun _ hut hu => ⟨hu, hut.trans ht.2⟩⟩
  indep := fun ht => L.indep (L.down_closed hσ ht.2 ht.1)
  inter_subset_convexHull := fun hs ht =>
    L.inter_subset_convexHull (L.down_closed hσ hs.2 hs.1) (L.down_closed hσ ht.2 ht.1)

/-- The faces of the closed simplex of $\sigma$ are faces of $L$. -/
theorem simplexClosure_faces_subset (L : Geometry.SimplicialComplex ℝ E) {σ : Finset E}
    (hσ : σ ∈ L.faces) : (simplexClosure L hσ).faces ⊆ L.faces :=
  fun _ ht => L.down_closed hσ ht.2 ht.1

/-- The closed simplex of a face has finitely many faces. -/
theorem simplexClosure_finite (L : Geometry.SimplicialComplex ℝ E) {σ : Finset E}
    (hσ : σ ∈ L.faces) : (simplexClosure L hσ).faces.Finite :=
  (σ.powerset.finite_toSet).subset fun t ht => by simpa using ht.2

/-- The underlying space of the closed simplex of $\sigma$ is the convex hull of $\sigma$. -/
theorem space_simplexClosure (L : Geometry.SimplicialComplex ℝ E) {σ : Finset E}
    (hσ : σ ∈ L.faces) : (simplexClosure L hσ).space = convexHull ℝ (σ : Set E) := by
  apply subset_antisymm
  · intro x hx
    obtain ⟨t, ht, hx⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hx
    exact convexHull_mono (by exact_mod_cast ht.2) hx
  · intro x hx
    exact Geometry.SimplicialComplex.mem_space_iff.2
      ⟨σ, ⟨L.nonempty_of_mem_faces hσ, subset_rfl⟩, hx⟩

/-- When $p \circ \iota$ fixes the vertices of $L$, the labelled faces of the closed simplex of
$\sigma$ are the nonempty subsets of $\iota(\sigma)$. -/
theorem labelFaces_simplexClosure (L : Geometry.SimplicialComplex ℝ E) {σ : Finset E}
    (hσ : σ ∈ L.faces) (hp : ∀ x ∈ L.vertices, p (ι x) = x) :
    labelFaces (simplexClosure L hσ) (simplexClosure_finite L hσ) ι =
      (σ.image ι).powerset.erase ∅ := by
  classical
  ext G
  rw [mem_labelFaces, mem_erase, mem_powerset]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨fun h => (ht.1.image ι).ne_empty h, image_subset_image ht.2⟩
  · rintro ⟨hne, hsub⟩
    refine ⟨G.image p, ⟨(nonempty_iff_ne_empty.2 hne).image p, ?_⟩, ?_⟩
    · rw [← image_eq_of_mem_labelFaces hp hσ]; exact image_subset_image hsub
    · ext y; simp only [mem_image]
      constructor
      · rintro ⟨x, ⟨g, hg, rfl⟩, rfl⟩
        obtain ⟨z, hz, rfl⟩ := mem_image.1 (hsub hg)
        rw [hp z (L.down_closed hσ (singleton_subset_iff.2 hz) (singleton_nonempty z))]; exact hg
      · intro hy
        obtain ⟨z, hz, rfl⟩ := mem_image.1 (hsub hy)
        exact ⟨p (ι z), ⟨ι z, hy, rfl⟩, by
          rw [hp z (L.down_closed hσ (singleton_subset_iff.2 hz) (singleton_nonempty z))]⟩

/-- The proper faces of $\sigma$ are faces of $L$ not containing $\sigma$. -/
theorem awayFrom_simplexClosure_subset (L : Geometry.SimplicialComplex ℝ E) {σ : Finset E}
    (hσ : σ ∈ L.faces) :
    ((simplexClosure L hσ).awayFrom σ).faces ⊆ (L.awayFrom σ).faces :=
  fun _ ht => ⟨simplexClosure_faces_subset L hσ ht.1, ht.2⟩

/-- A face is a face of its own closed simplex. -/
theorem mem_simplexClosure_self (L : Geometry.SimplicialComplex ℝ E) {σ : Finset E}
    (hσ : σ ∈ L.faces) : σ ∈ (simplexClosure L hσ).faces :=
  ⟨L.nonempty_of_mem_faces hσ, subset_rfl⟩

/-- The subcomplex away from $\sigma$ of a complex with finitely many faces has finitely many faces.
-/
theorem _root_.Geometry.SimplicialComplex.awayFrom_finite {L : Geometry.SimplicialComplex ℝ E} (hL
    : L.faces.Finite)
    (σ : Finset E) : (L.awayFrom σ).faces.Finite :=
  hL.subset fun _ h => h.1

section Facet

variable (L : Geometry.SimplicialComplex ℝ E) (σ : Finset E)

/-- **Punctured space.** The points of $|L|$ other than the barycenter of $\sigma$. -/
noncomputable def puncturedSet : Set (TopCat.of L.space) :=
  ((↑) : L.space → E) ⁻¹' {σ.centroid ℝ id}ᶜ

/-- The punctured space at the barycenter $b$ of a face is the complement of $\{b\}$ in $|L|$. -/
theorem puncturedSet_eq (L : Geometry.SimplicialComplex ℝ E) {σ : Finset E} (hσ : σ ∈ L.faces) :
    puncturedSet L σ =
      ({⟨σ.centroid ℝ id, Geometry.SimplicialComplex.centroid_mem_space hσ⟩} :
        Set (TopCat.of L.space))ᶜ := by
  ext x
  simp only [puncturedSet, Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff]
  exact ⟨fun h e => h (e ▸ rfl), fun h e => h (Subtype.ext e)⟩

/-- The points of $|L|$ outside the convex hull of $\sigma$. -/
def outsideFacet : Set (TopCat.of L.space) :=
  ((↑) : L.space → E) ⁻¹' (convexHull ℝ (σ : Set E))ᶜ

/-- For a facet $\sigma$ of a complex $L$ with finitely many faces, the closure in $|L|$ of the
points outside $\sigma$ lies in the interior of $|L|$ minus the barycenter of $\sigma$. -/
theorem closure_outsideFacet_subset {L : Geometry.SimplicialComplex ℝ E} (hL : L.faces.Finite)
    {σ : Finset E} (hσ : σ ∈ L.facets) :
    closure (outsideFacet L σ) ⊆ interior (puncturedSet L σ) := by
  have hA : IsOpen (puncturedSet L σ) :=
    isClosed_singleton.isOpen_compl.preimage continuous_subtype_val
  rw [hA.interior_eq]
  have hC : IsClosed (((↑) : L.space → E) ⁻¹' (L.awayFrom σ).space) :=
    (Geometry.SimplicialComplex.isClosed_space (Geometry.SimplicialComplex.awayFrom_finite hL
        σ)).preimage
      continuous_subtype_val
  refine (closure_minimal ?_ hC).trans ?_
  · intro x hx
    obtain ⟨t, ht, hxt⟩ := Geometry.SimplicialComplex.mem_space_iff.1 x.2
    refine Geometry.SimplicialComplex.mem_space_iff.2 ⟨t, ⟨ht, fun hσt => hx ?_⟩, hxt⟩
    rwa [(Geometry.SimplicialComplex.mem_facets.1 hσ).2 t ht hσt]
  · intro x hx hb
    exact Geometry.SimplicialComplex.centroid_notMem_space_awayFrom hσ.1 (hb ▸ hx)

end Facet

section FacetPairs

variable {L : Geometry.SimplicialComplex ℝ E} {σ : Finset E} (hσ : σ ∈ L.facets)

/-- The inclusion of pairs $(|\sigma|, |\partial\sigma|) \to (|L|, |L \setminus \sigma|)$ for a
facet $\sigma$, where $L \setminus \sigma$ is the subcomplex away from $\sigma$. -/
noncomputable def facetPairHom :
    spacePair (fun _ ht => ht.1 : ((simplexClosure L hσ.1).awayFrom σ).faces ⊆
      (simplexClosure L hσ.1).faces) ⟶
    spacePair (fun _ ht => ht.1 : (L.awayFrom σ).faces ⊆ L.faces) :=
  TopPair.ofHom (spaceInclusion (simplexClosure_faces_subset L hσ.1))
    (spaceInclusion (awayFrom_simplexClosure_subset L hσ.1)) (by ext; rfl)

/-- Points of the closed simplex of $\sigma$ lie in the convex hull of $\sigma$. -/
theorem mem_convexHull_of_mem_simplexClosure {x : E} (hx : x ∈ (simplexClosure L hσ.1).space) :
    x ∈ convexHull ℝ (σ : Set E) := by
  rwa [space_simplexClosure] at hx

/-- The inclusion of $(|\sigma|, |\partial\sigma|)$ into the excision source pair
$(|\sigma|, |\sigma| \setminus \{b\})$, with $b$ the barycenter of $\sigma$. -/
noncomputable def facetSourceHom :
    spacePair (fun _ ht => ht.1 : ((simplexClosure L hσ.1).awayFrom σ).faces ⊆
      (simplexClosure L hσ.1).faces) ⟶
    excisionSourcePair (TopCat.of L.space) (puncturedSet L σ) (outsideFacet L σ)ᶜ :=
  TopPair.ofHom
    (TopCat.ofHom ⟨fun x => ⟨⟨x.1, Geometry.SimplicialComplex.space_subset_of_faces_subset
        (simplexClosure_faces_subset L hσ.1) x.2⟩,
      fun h => h (mem_convexHull_of_mem_simplexClosure hσ x.2)⟩, by fun_prop⟩)
    (TopCat.ofHom ⟨fun x => ⟨⟨x.1, Geometry.SimplicialComplex.space_subset_of_faces_subset
        (simplexClosure_faces_subset L hσ.1)
      (Geometry.SimplicialComplex.space_awayFrom_subset x.2)⟩,
      fun h => Geometry.SimplicialComplex.centroid_notMem_space_awayFrom
        (mem_simplexClosure_self L hσ.1) (h ▸ x.2),
      fun h => h (mem_convexHull_of_mem_simplexClosure hσ
        (Geometry.SimplicialComplex.space_awayFrom_subset x.2))⟩, by fun_prop⟩)
    (by ext; rfl)

/-- For a face $\sigma$ of $L$ with barycenter $b$, the inclusion of pairs
$(|L|, |L \setminus \sigma|) \to (|L|, |L| \setminus \{b\})$, where $L \setminus \sigma$ is the
subcomplex away from $\sigma$. -/
noncomputable def faceTargetHom {L : Geometry.SimplicialComplex ℝ E} {σ : Finset E}
    (hσ : σ ∈ L.faces) :
    spacePair (fun _ ht => ht.1 : (L.awayFrom σ).faces ⊆ L.faces) ⟶
    excisionTargetPair (TopCat.of L.space) (puncturedSet L σ) :=
  TopPair.ofHom (𝟙 _)
    (TopCat.ofHom ⟨fun x => ⟨⟨x.1, Geometry.SimplicialComplex.space_awayFrom_subset x.2⟩,
      fun h => Geometry.SimplicialComplex.centroid_notMem_space_awayFrom hσ (h ▸ x.2)⟩,
      by fun_prop⟩)
    (by ext; rfl)

/-- The square of pair inclusions through excision commutes. -/
theorem facetPairHom_comp_faceTargetHom :
    facetPairHom hσ ≫ faceTargetHom hσ.1 =
      facetSourceHom hσ ≫ excisionTopPairHom (TopCat.of L.space) (puncturedSet L σ)
        (outsideFacet L σ)ᶜ := by
  ext <;> rfl

/-- The closed simplex of $\sigma$ is homeomorphic to the points of $|L|$ in the convex hull of
$\sigma$. -/
noncomputable def facetHomeomorph :
    (simplexClosure L hσ.1).space ≃ₜ ↥((outsideFacet L σ)ᶜ) where
  toFun x := ⟨⟨x.1, Geometry.SimplicialComplex.space_subset_of_faces_subset
      (simplexClosure_faces_subset L hσ.1) x.2⟩,
      fun h => h (mem_convexHull_of_mem_simplexClosure hσ x.2)⟩
  invFun y := ⟨y.1.1, by
    rw [space_simplexClosure]
    exact not_not.1 y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The punctured closed simplex of $\sigma$ is homeomorphic to the punctured points of $|L|$ in
the convex hull of $\sigma$. -/
noncomputable def facetPuncturedHomeomorph :
    ↥((simplexClosure L hσ.1).space \ {σ.centroid ℝ id}) ≃ₜ
      ↥(puncturedSet L σ ∩ (outsideFacet L σ)ᶜ) where
  toFun x := ⟨⟨x.1, Geometry.SimplicialComplex.space_subset_of_faces_subset
      (simplexClosure_faces_subset L hσ.1) x.2.1⟩,
      x.2.2, fun h => h (mem_convexHull_of_mem_simplexClosure hσ x.2.1)⟩
  invFun y := ⟨y.1.1, by
      rw [space_simplexClosure]
      exact not_not.1 y.2.2, y.2.1⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The inclusion into the excision source pair induces a quasi-isomorphism of relative chains. -/
theorem quasiIso_facetSourceHom :
    QuasiIso ((relativeSingularChainFunctor (ModuleCat.{0} ℚ) (ModuleCat.of ℚ ℚ)).map
      (facetSourceHom hσ)) := by
  refine quasiIso_relativeSingularChainMap_of_quasiIso _ _ _ ?_ ?_
  · have := quasiIso_singularChainMap_of_homotopyEquiv (ModuleCat.{0} ℚ) (ModuleCat.of ℚ ℚ)
      ((Geometry.SimplicialComplex.awayFromHomotopyEquiv (simplexClosure_finite L hσ.1)
        (mem_simplexClosure_self L hσ.1)).symm.trans
        (facetPuncturedHomeomorph hσ).toHomotopyEquiv)
    exact this
  · exact quasiIso_singularChainMap_of_homotopyEquiv (ModuleCat.{0} ℚ) (ModuleCat.of ℚ ℚ)
      (facetHomeomorph hσ).toHomotopyEquiv

/-- The punctured underlying space $|L| \setminus \{b\}$ as a subspace of $E$ and as a subspace of
$|L|$ are homeomorphic. -/
private noncomputable def puncturedHomeomorph {L : Geometry.SimplicialComplex ℝ E} {σ : Finset E} :
    ↥(L.space \ {σ.centroid ℝ id}) ≃ₜ ↥(puncturedSet L σ) where
  toFun x := ⟨⟨x.1, x.2.1⟩, x.2.2⟩
  invFun y := ⟨y.1.1, y.1.2, y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- **Puncturing at a barycenter.** For a face $\sigma$ of a geometric simplicial complex $L$ with
finitely many faces and barycenter $b$, the inclusion
$(|L|, |L \setminus \sigma|) \to (|L|, |L| \setminus \{b\})$ induces a quasi-isomorphism of rational
relative singular chain complexes. -/
theorem quasiIso_faceTargetHom {L : Geometry.SimplicialComplex ℝ E} (hL : L.faces.Finite)
    {σ : Finset E} (hσ : σ ∈ L.faces) :
    QuasiIso ((relativeSingularChainFunctor (ModuleCat.{0} ℚ) (ModuleCat.of ℚ ℚ)).map
      (faceTargetHom hσ)) := by
  refine quasiIso_relativeSingularChainMap_of_quasiIso _ _ _ ?_ ?_
  · have := quasiIso_singularChainMap_of_homotopyEquiv (ModuleCat.{0} ℚ) (ModuleCat.of ℚ ℚ)
      ((Geometry.SimplicialComplex.awayFromHomotopyEquiv hL hσ).symm.trans
        (puncturedHomeomorph (σ := σ)).toHomotopyEquiv)
    exact this
  · change QuasiIso (((singularChainComplexFunctor (ModuleCat.{0} ℚ)).obj (ModuleCat.of ℚ ℚ)).map
      (𝟙 _))
    rw [CategoryTheory.Functor.map_id]
    infer_instance

end FacetPairs

/-- **Excision for a facet.** For a facet $\sigma$ of a geometric simplicial complex $L$ with
finitely many faces, the inclusion $(|\sigma|, |\partial\sigma|) \to (|L|, |L \setminus \sigma|)$
induces a quasi-isomorphism of rational relative singular chain complexes. -/
theorem quasiIso_facetPairHom {L : Geometry.SimplicialComplex ℝ E} (hL : L.faces.Finite)
    {σ : Finset E} (hσ : σ ∈ L.facets) :
    QuasiIso ((relativeSingularChainFunctor (ModuleCat.{0} ℚ) (ModuleCat.of ℚ ℚ)).map
      (facetPairHom hσ)) := by
  have hexc : QuasiIso ((relativeSingularChainFunctor (ModuleCat.{0} ℚ) (ModuleCat.of ℚ ℚ)).map
      (excisionTopPairHom (TopCat.of L.space) (puncturedSet L σ) (outsideFacet L σ)ᶜ)) :=
    excisionMap_quasiIsoULift_of_closure_subset_interior (ModuleCat.of ℚ ℚ)
        (ModuleCat.isSeparator_self ℚ)
      (TopCat.of L.space) (puncturedSet L σ) (outsideFacet L σ) (ModuleCat.of ℚ ℚ)
      (closure_outsideFacet_subset hL hσ)
  have hs := quasiIso_facetSourceHom hσ
  have ht := quasiIso_faceTargetHom hL hσ.1
  have hcomp : QuasiIso ((relativeSingularChainFunctor (ModuleCat.{0} ℚ) (ModuleCat.of ℚ ℚ)).map
      (facetPairHom hσ) ≫ (relativeSingularChainFunctor (ModuleCat.{0} ℚ) (ModuleCat.of ℚ ℚ)).map
      (faceTargetHom hσ.1)) := by
    rw [← CategoryTheory.Functor.map_comp, facetPairHom_comp_faceTargetHom,
      CategoryTheory.Functor.map_comp]
    infer_instance
  exact quasiIso_of_comp_right (hφ := ht) (hφφ' := hcomp) _ _

end MathlibExt.AlgebraicTopology.SimplicialComplex
