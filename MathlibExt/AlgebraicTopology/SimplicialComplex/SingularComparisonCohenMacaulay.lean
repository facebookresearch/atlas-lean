/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SimplicialComplex.SingularComparison
public import MathlibExt.AlgebraicTopology.SingularHomology.CoefficientChange
public import MathlibExt.AlgebraicTopology.SingularHomology.SphereLocalVanishing
public import MathlibExt.Combinatorics.DehnSommerville
public import MathlibExt.AlgebraicTopology.SimplicialComplex.LinkChains
public import MathlibExt.Combinatorics.SimplicialSphereVertexScheme
public import MathlibExt.Combinatorics.CohenMacaulayPartitionability

/-!
# The vertex scheme of a simplicial sphere is Cohen–Macaulay

Let `X` be a finite simplicial `(d-1)`-sphere (`FiniteSimplicialSphere d`). Its facets all have
`d` vertices (`card_eq_of_mem_facets`). We show that its vertex scheme `vertexScheme X.K` is
Cohen–Macaulay over `ℚ` (`isCohenMacaulayOverRat_vertexScheme`): the link of every face has
vanishing reduced rational homology below its top dimension (Reisner's criterion).

For a nonempty face `F` with barycenter `b`, the link chains of `LinkChains` identify the reduced
Betti numbers of the link with relative Betti numbers of the pair (vertex scheme, faces not
containing `F`), which `finrank_relativeSingularHomology` identifies with the dimensions of
`H_*(|X|, |X \ F|; ℚ)`. Deforming `|X| \ {b}` onto `|X \ F|` turns these into the local
homology groups `H_*(|X|, |X| \ {b})`, which vanish below degree `d - 1` because `|X|` is a
topological `(d-1)`-manifold. The link of the empty face is the whole vertex scheme, whose reduced
Betti numbers are those of the sphere `S^{d-1}`.

## References

* G. Reisner, *Cohen–Macaulay quotients of polynomial rings*, Advances in Mathematics 21 (1976),
  30–49.
* R. P. Stanley, *Combinatorics and Commutative Algebra*, 2nd ed., Birkhäuser, 1996, Chapter II.
-/

@[expose] public section

open Finset CategoryTheory Limits
open MathlibExt.Combinatorics.RationalSimplicialHomologyShared
open _root_.AlgebraicTopology

open Geometry.SimplicialComplex (awayFrom_le exists_mem_facets_superset)

namespace MathlibExt.AlgebraicTopology.SimplicialComplex

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Vanishing from local homology.** Let $\sigma$ be a face of a geometric simplicial complex $L$
with finitely many faces and barycenter $b$. If the local homology $H_n(|L|, |L| \setminus \{b\})$
with coefficients in the abelian group $\mathbb{Q}$ vanishes, then $H_n(|L|, |L \setminus \sigma|;
\mathbb{Q}) = 0$, where $L \setminus \sigma$ is the subcomplex away from $\sigma$. -/
theorem finrank_relativeSingularHomology_awayFrom_eq_zero {L : Geometry.SimplicialComplex ℝ E}
    (hL : L.faces.Finite) {σ : Finset E} (hσ : σ ∈ L.faces) (n : ℕ)
    (h : IsZero (localSingularHomology (AddCommGrpCat.of ℚ) n (TopCat.of L.space)
      ⟨σ.centroid ℝ id, Geometry.SimplicialComplex.centroid_mem_space hσ⟩)) :
    Module.finrank ℚ ((relativeSingularHomologyFunctor (ModuleCat.{0} ℚ) (ModuleCat.of ℚ ℚ) n).obj
      (spacePair (fun _ ht => ht.1 : (L.awayFrom σ).faces ⊆ L.faces))) = 0 := by
  have hq := quasiIso_faceTargetHom hL hσ
  have e := (asIso (HomologicalComplex.homologyMap
    ((relativeSingularChainFunctor (ModuleCat.{0} ℚ) (ModuleCat.of ℚ ℚ)).map (faceTargetHom hσ)) n))
  have hz : IsZero ((relativeSingularHomologyFunctor (ModuleCat.{0} ℚ) (ModuleCat.of ℚ ℚ) n).obj
      (excisionTargetPair (TopCat.of L.space) (puncturedSet L σ))) := by
    rw [excisionTargetPair, TopPair.excisionTarget, puncturedSet_eq L hσ]
    exact isZero_relativeSingularHomology_of_isZero_addCommGrp _ n h
  have : Subsingleton ((relativeSingularHomologyFunctor (ModuleCat.{0} ℚ) (ModuleCat.of ℚ ℚ) n).obj
      (spacePair (fun _ ht => ht.1 : (L.awayFrom σ).faces ⊆ L.faces))) :=
    ModuleCat.subsingleton_of_isZero (hz.of_iso e)
  exact Module.finrank_zero_of_subsingleton

open MathlibExt.Combinatorics.SimplicialSphereShared MathlibExt.Combinatorics.VertexScheme
open MathlibExt.Combinatorics.CohenMacaulayPartitionabilityAMR156Problem0005Wanted

/-- If every facet of a geometric simplicial complex $K$ with finitely many faces has $d$ vertices,
then every member of the vertex scheme of $K$ has at most $d$ elements. -/
theorem card_le_of_mem_vertexScheme {d : ℕ} {K : Geometry.SimplicialComplex ℝ E}
    (hK : K.faces.Finite) (hpure : ∀ σ ∈ K.facets, σ.card = d) {G : Finset ℕ}
    (hG : G ∈ vertexScheme K) : G.card ≤ d := by
  rcases (mem_vertexScheme hK).1 hG with rfl | ⟨s, hs, rfl⟩
  · simp
  · obtain ⟨u, hu, hsu⟩ := exists_mem_facets_superset hK hs
    rw [card_image hK hs, ← hpure u hu]
    exact card_le_card hsu

/-- If every member of $S$ has at most $d$ elements and $k$ is less than the largest number of
elements of a member of $\operatorname{lk}_S F$, then $k + \#F < d$. -/
theorem add_card_lt_of_lt_topCard_link {d : ℕ} {S : Finset (Finset ℕ)}
    (hS : ∀ G ∈ S, G.card ≤ d) {F : Finset ℕ} {k : ℕ} (hk : k < topCard (link S F)) :
    k + F.card < d := by
  obtain ⟨G, hG, hkG⟩ := Finset.lt_sup_iff.1 hk
  simp only [link, mem_filter] at hG
  have := hS _ hG.2.2
  rw [card_union_of_disjoint hG.2.1] at this
  omega

/-- For a face $s$ of $K$, the members of the vertex scheme of $K$ not containing the label set of
$s$ form the vertex scheme of the subcomplex of $K$ away from $s$. -/
theorem filter_not_superset_vertexScheme {K : Geometry.SimplicialComplex ℝ E}
    (hK : K.faces.Finite) {s : Finset E} (hs : s ∈ K.faces) :
    (vertexScheme K).filter (fun G => ¬ s.image (vertexLabel K) ⊆ G) =
      insert ∅ ((hK.subset ((awayFrom_le (K := K) (F := s)))).toFinset.image
        (Finset.image (vertexLabel K))) := by
  ext G
  simp only [mem_filter, mem_insert, mem_image, Set.Finite.mem_toFinset,
    Geometry.SimplicialComplex.mem_faces_awayFrom]
  rw [mem_vertexScheme hK]
  constructor
  · rintro ⟨rfl | ⟨t, ht, rfl⟩, hst⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨t, ⟨ht, fun h => hst ((image_subset_image_iff hK hs ht).2 h)⟩, rfl⟩
  · rintro (rfl | ⟨t, ⟨ht, hst⟩, rfl⟩)
    · exact ⟨Or.inl rfl, fun h => image_ne_empty hs (subset_empty.1 h)⟩
    · exact ⟨Or.inr ⟨t, ht, rfl⟩, fun h => hst ((image_subset_image_iff hK hs ht).1 h)⟩

/-- The link of the empty set is the whole family. -/
theorem link_empty (S : Finset (Finset ℕ)) : link S ∅ = S := by
  ext G
  simp [link]

/-- A geometric simplicial complex with finitely many faces has countably many vertices. -/
private theorem vertices_countable {K : Geometry.SimplicialComplex ℝ E} (hK : K.faces.Finite) :
    K.vertices.Countable := by
  rw [Geometry.SimplicialComplex.vertices_eq]
  exact (hK.biUnion fun s _ => s.finite_toSet).countable

/-- **Purity of simplicial spheres.** Every facet of a finite simplicial $(d-1)$-sphere has $d$
vertices. For $d = 0$ the sphere is empty and has no faces; for $d \ge 1$ this is the first part of
the Euler relations `MathlibExt.Combinatorics.DehnSommerville.isEulerian_vertexScheme`. -/
theorem card_eq_of_mem_facets {d : ℕ} (X : FiniteSimplicialSphere d)
    {σ : Finset (EuclideanSpace ℝ (Fin d))} (hσ : σ ∈ X.K.facets) : σ.card = d := by
  have hs := Geometry.SimplicialComplex.facets_subset hσ
  rcases d with _ | m
  · obtain ⟨h⟩ := X.sphere_homeomorph
    obtain ⟨v, hv⟩ := X.K.nonempty_of_mem_faces hs
    have hvK : v ∈ X.K.space :=
      Geometry.SimplicialComplex.mem_space_iff.2 ⟨σ, hs, subset_convexHull ℝ _ hv⟩
    have h1 := mem_sphere_zero_iff_norm.1 (h ⟨v, hvK⟩).2
    rw [Subsingleton.elim (h ⟨v, hvK⟩).1 0, norm_zero] at h1
    exact absurd h1 zero_ne_one
  · rw [← card_image X.finite_faces hs]
    exact (MathlibExt.Combinatorics.DehnSommerville.isEulerian_vertexScheme X).1 _
      ((isFacet_image_iff X.finite_faces hs).2 hσ)

/-- **Simplicial spheres are Cohen–Macaulay.** Let $X$ be a finite simplicial $(d-1)$-sphere. Then
the vertex scheme of $X$ is Cohen–Macaulay over $\mathbb{Q}$: for
every face $F$ (the empty face included), the reduced rational homology of
$\operatorname{lk} F$ vanishes below its top dimension.

For $F \ne \emptyset$ with barycenter $b$,
$\tilde H_{k-1}(\operatorname{lk} F) \cong H_{k + \#F - 1}(|X|, |X \setminus F|)
\cong H_{k + \#F - 1}(|X|, |X| \setminus \{b\})$, the local homology of a $(d-1)$-manifold, which
vanishes below degree $d - 1$. For $F = \emptyset$ the link is the whole complex, whose reduced
homology is that of $S^{d-1}$.

Source: G. Reisner, *Cohen–Macaulay quotients of polynomial rings*, Advances in Mathematics 21
(1976), 30–49; R. P. Stanley, *Combinatorics and Commutative Algebra*, 2nd ed., Birkhäuser, 1996,
Chapter II. -/
theorem isCohenMacaulayOverRat_vertexScheme {d : ℕ} (X : FiniteSimplicialSphere d) :
    IsCohenMacaulayOverRat (vertexScheme X.K) := by
  have hpure : ∀ σ ∈ X.K.facets, σ.card = d := fun σ hσ => card_eq_of_mem_facets X hσ
  intro F hF k hk
  obtain ⟨h⟩ := X.sphere_homeomorph
  have hK := X.finite_faces
  have hι : Set.InjOn (vertexLabel X.K) X.K.vertices :=
    vertexLabel_injOn (vertices_countable hK)
  have hkF := add_card_lt_of_lt_topCard_link
    (fun G hG => card_le_of_mem_vertexScheme hK hpure hG) hk
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  rcases (mem_vertexScheme hK).1 hF with rfl | ⟨s, hs, rfl⟩
  · rw [link_empty]
    rw [link_empty] at hk
    rcases k with _ | i
    · -- a vertex exists
      obtain ⟨G, hG, hGpos⟩ := Finset.lt_sup_iff.1 hk
      rcases (mem_vertexScheme hK).1 hG with rfl | ⟨s, hs, rfl⟩
      · simp at hGpos
      obtain ⟨v, hv⟩ := Geometry.SimplicialComplex.nonempty_of_mem_faces hs
      have hvK : {v} ∈ X.K.faces :=
        X.K.down_closed hs (singleton_subset_iff.2 hv) (singleton_nonempty v)
      have hrk := rank_boundaryMatrix_zero_eq_one (empty_mem_vertexScheme (K := X.K))
        (v := vertexLabel X.K v) (by simpa using image_mem_vertexScheme hK hvK)
      have h0 : facesOfCard (vertexScheme X.K) 0 = {∅} := by
        ext G
        simp only [facesOfCard, mem_filter, card_eq_zero, mem_singleton]
        exact ⟨fun h => h.2, fun h => by subst h; exact ⟨empty_mem_vertexScheme, rfl⟩⟩
      rw [reducedBetti, ite_eq_left rfl, hrk, h0]
      simp
    · have hS := finrank_reducedSingularHomology X.K hK hι i
      rw [← vertexScheme_eq hK] at hS
      rw [← hS]
      have hz : IsZero (reducedSingularHomology (ModuleCat.{0} ℚ) (ModuleCat.of ℚ ℚ) i
          (TopCat.of X.K.space)) := by
        let e : TopCat.of X.K.space ≅ TopCat.sphere.{0} m :=
          TopCat.isoOfHomeo (h.trans Homeomorph.ulift.symm)
        rcases i with _ | j
        · have := pathConnectedSpace_sphere m (by omega)
          have : PathConnectedSpace (TopCat.of X.K.space) :=
            Homeomorph.pathConnectedSpace (TopCat.homeoOfIso e).symm
          exact isZero_reducedSingularHomologyZero_of_pathConnectedSpace _ _ _
        · refine IsZero.of_iso ?_ ((reducedSingularHomologyFunctorIso (ModuleCat.{0} ℚ)
            (ModuleCat.of ℚ ℚ) (j + 1) (Nat.succ_ne_zero j)).app (TopCat.of X.K.space))
          refine IsZero.of_iso ?_ ((((singularHomologyFunctor (ModuleCat.{0} ℚ) (j + 1)).obj
            (ModuleCat.of ℚ ℚ))).mapIso e)
          exact isZero_singularHomology_of_isZero_addCommGrp _ _
            (isZero_sphereHomology_of_ne _ m (j + 1) (Nat.succ_ne_zero j) (by omega))
      have : Subsingleton (reducedSingularHomology (ModuleCat.{0} ℚ) (ModuleCat.of ℚ ℚ) i
          (TopCat.of X.K.space)) := ModuleCat.subsingleton_of_isZero hz
      rw [Module.finrank_zero_of_subsingleton]
      rfl
  · have hcard := card_image hK hs
    have hpos : 0 < s.card := (Geometry.SimplicialComplex.nonempty_of_mem_faces hs).card_pos
    rw [← relativeBetti_closedStarComplement (isSimplicialComplex_vertexScheme hK),
      filter_not_superset_vertexScheme hK hs, vertexScheme_eq hK, hcard,
      show k + s.card = (k + s.card - 1) + 1 by omega,
      ← finrank_relativeSingularHomology ((awayFrom_le (K := X.K) (F := s))) hK hι,
      finrank_relativeSingularHomology_awayFrom_eq_zero hK hs]
    · rfl
    · exact isZero_localSingularHomology_of_homeomorph_sphere _ (M := TopCat.of X.K.space) h _
        (by omega)

end MathlibExt.AlgebraicTopology.SimplicialComplex
