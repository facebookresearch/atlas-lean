/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SimplicialComplex.SingularComparisonExcision
public import MathlibExt.Analysis.Convex.SimplicialComplex.EulerCharacteristic
public import MathlibExt.Algebra.Homology.ShortComplex.MiddleQuasiIso
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Algebra.Category.ModuleCat.Biproducts

/-!
# Simplicial and singular rational homology of a finite geometric simplicial complex

Let `L` be a geometric simplicial complex with finitely many faces in a real normed space `E` and
`ι : E → ℕ` injective on its vertices. Its label scheme
`insert ∅ (hL.toFinset.image (Finset.image ι))` is a finite abstract simplicial complex on `ℕ`,
whose rational simplicial homology is computed by
`MathlibExt.Combinatorics.RationalSimplicialHomologyShared.reducedBetti`.

* `quasiIso_faceChainMap`: the map from simplicial chains to singular chains sending a face to
  its affine singular simplex (vertices in increasing label order) is a quasi-isomorphism.
* `finrank_reducedSingularHomology`: `dim H̃ᵢ(|L|; ℚ) = reducedBetti S (i + 1)`.
* `finrank_singularHomology`: `dim Hᵢ(|L|; ℚ)` is the reduced Betti number of the labelled faces
  without the empty face, indexed by `i + 1`.
* `finrank_relativeSingularHomology`: for a subcomplex `L₀`,
  `dim Hᵢ(|L|, |L₀|; ℚ) = relativeBetti S S₀ (i + 1)`.

The proof is by induction on the number of faces: removing a facet `σ` gives a short exact
sequence of chain complexes on each side, the facet's relative term is handled by excision
(`quasiIso_facetPairHom`) and the closed simplex by contractibility.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Chapter 2.
-/

@[expose] public section

open Finset CategoryTheory Limits Simplicial
open MathlibExt.Combinatorics.RationalSimplicialHomologyShared
open _root_.AlgebraicTopology

open Geometry.SimplicialComplex (awayFrom_le exists_mem_facets_superset)

namespace MathlibExt.AlgebraicTopology.SimplicialComplex

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {ι : E → ℕ} {p : ℕ → E}

/-- **Simplicial chains of a pair.** For a subcomplex $L_0 \le L$, the short exact sequence
$0 \to C(L_0) \to C(L) \to C(L, L_0) \to 0$ of rational simplicial chain complexes of labelled
faces. -/
noncomputable abbrev simplicialPairShortComplex {L₀ L : Geometry.SimplicialComplex ℝ E}
    (h : L₀.faces ⊆ L.faces) (hL₀ : L₀.faces.Finite) (hL : L.faces.Finite)
    (hp : ∀ x ∈ L.vertices, p (ι x) = x) : ShortComplex (ChainComplex (ModuleCat.{0} ℚ) ℕ) :=
  ShortComplex.mk _ _ (simplicialInclusion_comp_simplicialProjection
    (isLowerIn_labelFaces (hL' := hL₀) (hL := hL) h hp) (isIntervalClosedFamily_labelFaces hp))

/-- The simplicial chain sequence of a pair is short exact. -/
theorem simplicialPairShortComplex_shortExact {L₀ L : Geometry.SimplicialComplex ℝ E}
    (h : L₀.faces ⊆ L.faces) (hL₀ : L₀.faces.Finite) (hL : L.faces.Finite)
    (hp : ∀ x ∈ L.vertices, p (ι x) = x) :
    (simplicialPairShortComplex h hL₀ hL hp).ShortExact :=
  simplicial_shortExact _ _

/-- Simplicial chains of $L_0$, mapped to singular chains of $|L|$, vanish in relative chains. -/
theorem simplicialPair_f_comp_eq_zero {L₀ L : Geometry.SimplicialComplex ℝ E}
    (h : L₀.faces ⊆ L.faces) (hL₀ : L₀.faces.Finite) (hL : L.faces.Finite)
    (hp : ∀ x ∈ L.vertices, p (ι x) = x) :
    (simplicialPairShortComplex h hL₀ hL hp).f ≫ faceChainMap (hL := hL) hp ≫
      relativeSingularChainQuotient _ (ModuleCat.of ℚ ℚ) (spacePair h) = 0 := by
  have h0 : SSet.chainComplexMap (TopCat.toSSet.map (spaceInclusion h)) (ModuleCat.of ℚ ℚ) ≫
      relativeSingularChainQuotient _ (ModuleCat.of ℚ ℚ) (spacePair h) = 0 :=
    ((singularPairShortComplexFunctor (ModuleCat.{0} ℚ) (ModuleCat.of ℚ ℚ)).obj (spacePair h)).zero
  have hn := faceChainMap_naturality (hL' := hL₀) (hL := hL) h hp
  calc simplicialInclusion (isLowerIn_labelFaces h hp) (isIntervalClosedFamily_labelFaces hp) ≫
        faceChainMap (hL := hL) hp ≫ relativeSingularChainQuotient _ (ModuleCat.of ℚ ℚ) (spacePair
            h)
      = (simplicialInclusion (isLowerIn_labelFaces h hp) (isIntervalClosedFamily_labelFaces hp) ≫
        faceChainMap (hL := hL) hp) ≫ relativeSingularChainQuotient _ (ModuleCat.of ℚ ℚ) (spacePair
            h) :=
        (Category.assoc _ _ _).symm
    _ = (faceChainMap (hL := hL₀) _ ≫
        SSet.chainComplexMap (TopCat.toSSet.map (spaceInclusion h)) (ModuleCat.of ℚ ℚ)) ≫
          relativeSingularChainQuotient _ (ModuleCat.of ℚ ℚ) (spacePair h) := by rw [hn]
    _ = faceChainMap (hL := hL₀) _ ≫
        (SSet.chainComplexMap (TopCat.toSSet.map (spaceInclusion h)) (ModuleCat.of ℚ ℚ) ≫
          relativeSingularChainQuotient _ (ModuleCat.of ℚ ℚ) (spacePair h)) := Category.assoc _ _ _
    _ = 0 := by rw [h0, comp_zero]

/-- **Relative comparison map.** For a subcomplex $L_0 \le L$, the chain map from the relative
simplicial chains $C(L, L_0)$ to the rational relative singular chains of $(|L|, |L_0|)$ induced
by `faceChainMap`. -/
noncomputable def relativeFaceChainMap {L₀ L : Geometry.SimplicialComplex ℝ E}
    (h : L₀.faces ⊆ L.faces) (hL₀ : L₀.faces.Finite) (hL : L.faces.Finite)
    (hp : ∀ x ∈ L.vertices, p (ι x) = x) :
    (simplicialPairShortComplex h hL₀ hL hp).X₃ ⟶
      (relativeSingularChainFunctor (ModuleCat.{0} ℚ) (ModuleCat.of ℚ ℚ)).obj (spacePair h) :=
  have hS := simplicialPairShortComplex_shortExact h hL₀ hL hp
  have := hS.epi_g
  hS.exact.gIsCokernel.desc (CokernelCofork.ofπ
    (faceChainMap (hL := hL) hp ≫ relativeSingularChainQuotient _ (ModuleCat.of ℚ ℚ) (spacePair h))
    (simplicialPair_f_comp_eq_zero h hL₀ hL hp))

/-- The relative comparison map is induced by the absolute one. -/
theorem simplicialProjection_comp_relativeFaceChainMap {L₀ L : Geometry.SimplicialComplex ℝ E}
    (h : L₀.faces ⊆ L.faces) (hL₀ : L₀.faces.Finite) (hL : L.faces.Finite)
    (hp : ∀ x ∈ L.vertices, p (ι x) = x) :
    (simplicialPairShortComplex h hL₀ hL hp).g ≫ relativeFaceChainMap h hL₀ hL hp =
      faceChainMap (hL := hL) hp ≫ relativeSingularChainQuotient _ (ModuleCat.of ℚ ℚ) (spacePair h)
          := by
  have hS := simplicialPairShortComplex_shortExact h hL₀ hL hp
  have := hS.epi_g
  exact Cofork.IsColimit.π_desc hS.exact.gIsCokernel

/-- The comparison maps form a morphism from the simplicial to the singular short exact sequence of
the pair $(L, L_0)$. -/
noncomputable def pairComparison {L₀ L : Geometry.SimplicialComplex ℝ E}
    (h : L₀.faces ⊆ L.faces) (hL₀ : L₀.faces.Finite) (hL : L.faces.Finite)
    (hp : ∀ x ∈ L.vertices, p (ι x) = x) :
    simplicialPairShortComplex h hL₀ hL hp ⟶
      (singularPairShortComplexFunctor (ModuleCat.{0} ℚ) (ModuleCat.of ℚ ℚ)).obj (spacePair h) where
  τ₁ := faceChainMap (hL := hL₀) (fun x hx => hp x
      (Geometry.SimplicialComplex.vertices_subset_of_faces_subset h hx))
  τ₂ := faceChainMap (hL := hL) hp
  τ₃ := relativeFaceChainMap h hL₀ hL hp
  comm₁₂ := (faceChainMap_naturality (hL' := hL₀) (hL := hL) h hp).symm
  comm₂₃ := (simplicialProjection_comp_relativeFaceChainMap h hL₀ hL hp).symm

/-- If the comparison maps of $L_0$ and $L$ are quasi-isomorphisms, so is the relative comparison
map of $(L, L_0)$. -/
theorem quasiIso_relativeFaceChainMap {L₀ L : Geometry.SimplicialComplex ℝ E}
    (h : L₀.faces ⊆ L.faces) (hL₀ : L₀.faces.Finite) (hL : L.faces.Finite)
    (hp : ∀ x ∈ L.vertices, p (ι x) = x)
    (h₀ : QuasiIso (faceChainMap (hL := hL₀) (fun x hx => hp x
        (Geometry.SimplicialComplex.vertices_subset_of_faces_subset h hx))))
    (h₁ : QuasiIso (faceChainMap (hL := hL) hp)) :
    QuasiIso (relativeFaceChainMap h hL₀ hL hp) :=
  HomologicalComplex.HomologySequence.quasiIso_τ₃ (pairComparison h hL₀ hL hp)
    (simplicialPairShortComplex_shortExact h hL₀ hL hp)
    (singularPairShortComplex_shortExact _ _ _) h₀ h₁

/-- If the comparison map of $L_0$ and the relative comparison map of $(L, L_0)$ are
quasi-isomorphisms, so is the comparison map of $L$. -/
theorem quasiIso_faceChainMap_of_relative {L₀ L : Geometry.SimplicialComplex ℝ E}
    (h : L₀.faces ⊆ L.faces) (hL₀ : L₀.faces.Finite) (hL : L.faces.Finite)
    (hp : ∀ x ∈ L.vertices, p (ι x) = x)
    (h₀ : QuasiIso (faceChainMap (hL := hL₀) (fun x hx => hp x
        (Geometry.SimplicialComplex.vertices_subset_of_faces_subset h hx))))
    (h₃ : QuasiIso (relativeFaceChainMap h hL₀ hL hp)) :
    QuasiIso (faceChainMap (hL := hL) hp) :=
  HomologicalComplex.HomologySequence.quasiIso_τ₂ (pairComparison h hL₀ hL hp)
    (simplicialPairShortComplex_shortExact h hL₀ hL hp)
    (singularPairShortComplex_shortExact _ _ _) h₀ h₃

/-- A point has exactly one singular $0$-simplex. -/
private noncomputable instance uniqueSingularZeroSimplexPUnit :
    Unique ((TopCat.toSSet.obj (TopCat.of PUnit.{1})) _⦋0⦌) :=
  @Equiv.unique _ _ (by
    refine ⟨⟨ContinuousMap.const _ PUnit.unit⟩, fun g => ?_⟩
    ext x) ((TopCat.of PUnit.{1}).toSSetObjEquiv _)

/-- The simplicial homology of a closed simplex is $\mathbb{Q}$ in degree $0$ and $0$ otherwise. -/
theorem finrank_homology_simplicialChainComplex_simplexClosure (L : Geometry.SimplicialComplex ℝ E)
    {σ : Finset E} (hσ : σ ∈ L.faces) (hp : ∀ x ∈ L.vertices, p (ι x) = x) (n : ℕ) :
    (Module.finrank ℚ ((simplicialChainComplex
      (labelFaces (simplexClosure L hσ) (simplexClosure_finite L hσ) ι)
      (isIntervalClosedFamily_labelFaces (fun x hx =>
        hp x (Geometry.SimplicialComplex.vertices_subset_of_faces_subset
            (simplexClosure_faces_subset L hσ) hx)))).homology n) : ℤ) =
      if n = 0 then 1 else 0 := by
  have hne : (σ.image ι).Nonempty := (L.nonempty_of_mem_faces hσ).image ι
  rw [finrank_homology_simplicialChainComplex _ empty_notMem_labelFaces]
  have key : labelFaces (simplexClosure L hσ) (simplexClosure_finite L hσ) ι =
      (σ.image ι).powerset.erase ∅ := labelFaces_simplexClosure L hσ hp
  simp only [key]
  rcases n with _ | m
  · rw [ite_eq_left rfl, reducedBetti_erase_empty_one, reducedBetti_powerset hne,
      rank_boundaryMatrix_zero_powerset hne]
    norm_num
  · rw [ite_eq_right (Nat.succ_ne_zero m), reducedBetti_erase_empty_of_two_le _ (by omega),
      reducedBetti_powerset hne]

/-- **The comparison map of a closed simplex.** For a face $\sigma$ of $L$, the comparison map of
the closed simplex of $\sigma$ is a quasi-isomorphism. -/
theorem quasiIso_faceChainMap_simplexClosure (L : Geometry.SimplicialComplex ℝ E)
    {σ : Finset E} (hσ : σ ∈ L.faces) (hp : ∀ x ∈ L.vertices, p (ι x) = x) :
    QuasiIso (faceChainMap (L := simplexClosure L hσ) (hL := simplexClosure_finite L hσ)
      (fun x hx => hp x (Geometry.SimplicialComplex.vertices_subset_of_faces_subset
          (simplexClosure_faces_subset L hσ) hx))) := by
  set K := simplexClosure L hσ
  set hpK : ∀ x ∈ K.vertices, p (ι x) = x :=
    fun x hx => hp x (Geometry.SimplicialComplex.vertices_subset_of_faces_subset
        (simplexClosure_faces_subset L hσ) hx)
  let c : TopCat.of K.space ⟶ TopCat.of PUnit.{1} := TopCat.isTerminalPUnit.from _
  have hconv : Convex ℝ K.space := by
    rw [space_simplexClosure]; exact convex_convexHull ℝ _
  have hKne : K.space.Nonempty := by
    rw [space_simplexClosure]
    exact (convexHull_nonempty_iff.2 (by exact_mod_cast L.nonempty_of_mem_faces hσ))
  have : ContractibleSpace K.space := hconv.contractibleSpace hKne
  have hc : QuasiIso (((singularChainComplexFunctor (ModuleCat.{0} ℚ)).obj (ModuleCat.of ℚ ℚ)).map
      c) := by
    rw [quasiIso_iff]
    intro n
    rw [quasiIsoAt_iff_isIso_homologyMap]
    exact isIso_singularHomologyAugmentationApp_of_contractibleSpace (ModuleCat.{0} ℚ)
        (ModuleCat.of ℚ ℚ) n
      (TopCat.of K.space)
  have hcomp : QuasiIso (faceChainMap (L := K) (hL := simplexClosure_finite L hσ) hpK ≫
      ((singularChainComplexFunctor (ModuleCat.{0} ℚ)).obj (ModuleCat.of ℚ ℚ)).map c) := by
    rw [quasiIso_iff]
    intro n
    rw [quasiIsoAt_iff_isIso_homologyMap]
    have hfin := finrank_homology_simplicialChainComplex_simplexClosure (ι := ι) L hσ hp n
    rcases n with _ | m
    · have hv := L.nonempty_of_mem_faces hσ
      obtain ⟨v, hv⟩ := hv
      have hG : ({ι v} : Finset ℕ) ∈ facesOfCard (labelFaces K (simplexClosure_finite L hσ) ι) 1 :=
        mem_filter.2 ⟨mem_labelFaces.2 ⟨{v}, ⟨singleton_nonempty v, singleton_subset_iff.2 hv⟩,
          image_singleton _ _⟩, card_singleton _⟩
      have hepi : Epi ((faceChainMap (L := K) (hL := simplexClosure_finite L hσ) hpK ≫
          ((singularChainComplexFunctor (ModuleCat.{0} ℚ)).obj (ModuleCat.of ℚ ℚ)).map c).f 0) := by
        rw [ModuleCat.epi_iff_surjective]
        intro y
        let e := coproductUniqueIso (fun _ : (TopCat.toSSet.obj (TopCat.of PUnit.{1})) _⦋0⦌ =>
          (ModuleCat.of ℚ ℚ))
        refine ⟨Pi.single ⟨_, hG⟩ (e.hom y : ℚ), ?_⟩
        change ((SSet.chainComplexMap (TopCat.toSSet.map c) (ModuleCat.of ℚ ℚ)).f 0)
          (Fintype.linearCombination ℚ (faceVector hpK) (Pi.single ⟨_, hG⟩ (e.hom y : ℚ))) = y
        rw [Fintype.linearCombination_apply_single, map_smul, faceVector,
          ← ConcreteCategory.comp_apply,
          SSet.ι_chainComplexMap_f, Subsingleton.elim ((TopCat.toSSet.map c).app _ _) default]
        change (e.hom y : ℚ) • (SSet.ιChainComplex (R := (ModuleCat.of ℚ ℚ)) _
          (default : (TopCat.toSSet.obj (TopCat.of PUnit.{1})) _⦋0⦌)).hom 1 = y
        rw [← map_smul, smul_eq_mul, mul_one]
        change ((Sigma.ι (fun _ => (ModuleCat.of ℚ ℚ)) default : (ModuleCat.of ℚ ℚ) ⟶ _)) (e.hom y)
            = y
        rw [← coproductUniqueIso_inv]
        exact e.hom_inv_id_apply y
      have : Epi (HomologicalComplex.homologyMap (faceChainMap (L := K)
          (hL := simplexClosure_finite L hσ) hpK ≫
          ((singularChainComplexFunctor (ModuleCat.{0} ℚ)).obj (ModuleCat.of ℚ ℚ)).map c) 0) :=
        HomologicalComplex.epi_homologyMap_of_epi_of_not_rel _ 0 (by simp)
      have e0 := (singularHomologyPUnitZeroIso (ModuleCat.{0} ℚ) (ModuleCat.of ℚ ℚ)).toLinearEquiv
      have : FiniteDimensional ℚ ((((singularChainComplexFunctor (ModuleCat.{0} ℚ)).obj
          (ModuleCat.of ℚ ℚ)).obj (TopCat.of PUnit.{1})).homology 0) :=
              LinearEquiv.finiteDimensional e0.symm
      refine ModuleCat.isIso_of_epi_of_finrank_eq _ ?_
      rw [show Module.finrank ℚ _ = 1 by exact_mod_cast hfin]
      exact (e0.finrank_eq.trans (Module.finrank_self ℚ)).symm
    · refine IsZero.isIso ?_ ?_ _
      · refine ModuleCat.isZero_of_finrank_eq_zero ?_
        simp only [Nat.succ_ne_zero, ite_false] at hfin
        exact_mod_cast hfin
      · exact isZero_singularHomology_punit (ModuleCat.{0} ℚ) (ModuleCat.of ℚ ℚ) (m + 1) (by omega)
  exact quasiIso_of_comp_right (hφ := hc) (hφφ' := hcomp) _ _

/-- For a facet $\sigma$ of $L$, the only labelled face of $L$ not in the subcomplex away from
$\sigma$ is $\iota(\sigma)$. -/
theorem labelFaces_sdiff_awayFrom {L : Geometry.SimplicialComplex ℝ E} (hL : L.faces.Finite)
    {σ : Finset E} (hσ : σ ∈ L.facets) (hp : ∀ x ∈ L.vertices, p (ι x) = x) :
    labelFaces L hL ι \ labelFaces (L.awayFrom σ) (Geometry.SimplicialComplex.awayFrom_finite hL σ)
        ι = {σ.image ι} := by
  classical
  ext G
  rw [mem_sdiff, mem_singleton]
  constructor
  · rintro ⟨hG, hG'⟩
    obtain ⟨t, ht, rfl⟩ := mem_labelFaces.1 hG
    by_contra hne
    refine hG' (mem_labelFaces.2 ⟨t, ⟨ht, fun hσt => hne ?_⟩, rfl⟩)
    rw [(Geometry.SimplicialComplex.mem_facets.1 hσ).2 t ht hσt]
  · rintro rfl
    refine ⟨mem_labelFaces.2 ⟨σ, hσ.1, rfl⟩, fun h => ?_⟩
    obtain ⟨t, ht, he⟩ := mem_labelFaces.1 h
    have : t = σ := by
      rw [← image_eq_of_mem_labelFaces hp ht.1, he, image_eq_of_mem_labelFaces hp hσ.1]
    exact ht.2 (this ▸ subset_rfl)

/-- A face is a facet of its own closed simplex. -/
theorem mem_facets_simplexClosure (L : Geometry.SimplicialComplex ℝ E) {σ : Finset E}
    (hσ : σ ∈ L.faces) : σ ∈ (simplexClosure L hσ).facets :=
  Geometry.SimplicialComplex.mem_facets.2 ⟨mem_simplexClosure_self L hσ,
    fun _ ht hσt => subset_antisymm hσt ht.2⟩

/-- **Removing a facet.** For a facet $\sigma$ of $L$, if the comparison map of the boundary
complex $\partial\sigma$ is a quasi-isomorphism, so is the relative comparison map of
$(L, L \setminus \sigma)$. -/
theorem quasiIso_relativeFaceChainMap_facet {L : Geometry.SimplicialComplex ℝ E}
    (hL : L.faces.Finite) {σ : Finset E} (hσ : σ ∈ L.facets) (hp : ∀ x ∈ L.vertices, p (ι x) = x)
    (hbd : QuasiIso (faceChainMap (L := (simplexClosure L hσ.1).awayFrom σ)
      (hL := Geometry.SimplicialComplex.awayFrom_finite (simplexClosure_finite L hσ.1) σ)
      (fun x hx => hp x (Geometry.SimplicialComplex.vertices_subset_of_faces_subset
          (Set.Subset.trans (awayFrom_le (K := _) (F := σ))
        (simplexClosure_faces_subset L hσ.1)) hx)))) :
    QuasiIso (relativeFaceChainMap ((awayFrom_le (K := L) (F := σ)))
      (Geometry.SimplicialComplex.awayFrom_finite hL σ) hL hp) := by
  classical
  set K := simplexClosure L hσ.1 with hK
  have hKfin : K.faces.Finite := simplexClosure_finite L hσ.1
  have hKL : K.faces ⊆ L.faces := simplexClosure_faces_subset L hσ.1
  have hpK : ∀ x ∈ K.vertices, p (ι x) = x := fun x hx => hp x
      (Geometry.SimplicialComplex.vertices_subset_of_faces_subset hKL hx)
  have hσK : σ ∈ K.facets := mem_facets_simplexClosure L hσ.1
  -- the relative comparison of the closed simplex is a quasi-isomorphism
  have hrelK : QuasiIso (relativeFaceChainMap ((awayFrom_le (K := K) (F := σ)))
      (Geometry.SimplicialComplex.awayFrom_finite hKfin σ) hKfin hpK) :=
    quasiIso_relativeFaceChainMap _ _ _ _ hbd (quasiIso_faceChainMap_simplexClosure L hσ.1 hp)
  -- the two relative families agree
  have hfam : labelFaces L hL ι \ labelFaces (L.awayFrom σ)
      (Geometry.SimplicialComplex.awayFrom_finite hL σ) ι =
      labelFaces K hKfin ι \ labelFaces (K.awayFrom σ) (Geometry.SimplicialComplex.awayFrom_finite
          hKfin σ) ι := by
    rw [labelFaces_sdiff_awayFrom hL hσ hp, labelFaces_sdiff_awayFrom hKfin hσK hpK]
  -- the identification of the two relative chain complexes
  let θ := simplicialRestriction hfam.le (fun _ _ σ' hσ' _ => hfam ▸ hσ')
    ((isLowerIn_labelFaces (hL' := Geometry.SimplicialComplex.awayFrom_finite hKfin σ) (hL := hKfin)
      ((awayFrom_le (K := K) (F := σ))) hpK).isIntervalClosedFamily_sdiff
        (isIntervalClosedFamily_labelFaces hpK))
    ((isLowerIn_labelFaces (hL' := Geometry.SimplicialComplex.awayFrom_finite hL σ) (hL := hL)
      ((awayFrom_le (K := L) (F := σ))) hp).isIntervalClosedFamily_sdiff
        (isIntervalClosedFamily_labelFaces hp))
  have hθ : IsIso θ := isIso_simplicialRestriction hfam _ _
  -- the square
  have hsq : θ ≫ relativeFaceChainMap ((awayFrom_le (K := L) (F := σ)))
      (Geometry.SimplicialComplex.awayFrom_finite hL σ) hL hp =
      relativeFaceChainMap ((awayFrom_le (K := K) (F := σ)))
          (Geometry.SimplicialComplex.awayFrom_finite hKfin σ) hKfin hpK ≫
        (relativeSingularChainFunctor (ModuleCat.{0} ℚ) (ModuleCat.of ℚ ℚ)).map (facetPairHom hσ)
            := by
    have hSK := simplicialPairShortComplex_shortExact ((awayFrom_le (K := K) (F := σ)))
      (Geometry.SimplicialComplex.awayFrom_finite hKfin σ) hKfin hpK
    have := hSK.epi_g
    rw [← cancel_epi (simplicialPairShortComplex ((awayFrom_le (K := K) (F := σ)))
      (Geometry.SimplicialComplex.awayFrom_finite hKfin σ) hKfin hpK).g]
    have hA : (simplicialPairShortComplex ((awayFrom_le (K := K) (F := σ)))
        (Geometry.SimplicialComplex.awayFrom_finite hKfin σ) hKfin hpK).g ≫ θ =
        simplicialInclusion (isLowerIn_labelFaces (hL' := hKfin) (hL := hL) hKL hp)
          (isIntervalClosedFamily_labelFaces hp) ≫
        (simplicialPairShortComplex ((awayFrom_le (K := L) (F := σ)))
            (Geometry.SimplicialComplex.awayFrom_finite hL σ) hL
          hp).g := by
      ext n : 1
      refine ModuleCat.hom_ext (LinearMap.ext
        fun (x : facesOfCard (labelFaces K hKfin ι) (n + 1) → ℚ) =>
        funext fun τ => ?_)
      have hτ : τ.1 ∈ labelFaces K hKfin ι := by
        have h1 : τ.1 ∈ labelFaces L hL ι \ labelFaces (L.awayFrom σ)
            (Geometry.SimplicialComplex.awayFrom_finite hL σ) ι :=
          (mem_filter.1 τ.2).1
        have h2 : τ.1 ∈ labelFaces K hKfin ι \ labelFaces (K.awayFrom σ)
            (Geometry.SimplicialComplex.awayFrom_finite hKfin σ) ι := by
          rw [← hfam]; exact h1
        exact (mem_sdiff.1 h2).1
      change x (facesOfCardMap sdiff_subset (n + 1) (facesOfCardMap hfam.le (n + 1) τ)) =
        extendByZero (n + 1) x (facesOfCardMap sdiff_subset (n + 1) τ)
      have hτ' : (facesOfCardMap sdiff_subset (n + 1) τ).1 ∈ labelFaces K hKfin ι := hτ
      rw [extendByZero_apply]
      simp only [hτ', ↓reduceDIte]
      rfl
    have hq := relativeSingularChainQuotient_naturality (ModuleCat.{0} ℚ) (ModuleCat.of ℚ ℚ)
        (facetPairHom hσ)
    have hn := faceChainMap_naturality (hL' := hKfin) (hL := hL) hKL hp
    calc _ = ((simplicialPairShortComplex ((awayFrom_le (K := K) (F := σ)))
          (Geometry.SimplicialComplex.awayFrom_finite hKfin σ) hKfin hpK).g ≫ θ) ≫
          relativeFaceChainMap ((awayFrom_le (K := L) (F := σ)))
              (Geometry.SimplicialComplex.awayFrom_finite hL σ) hL hp :=
          (Category.assoc _ _ _).symm
      _ = simplicialInclusion (isLowerIn_labelFaces (hL' := hKfin) (hL := hL) hKL hp)
          (isIntervalClosedFamily_labelFaces hp) ≫
          ((simplicialPairShortComplex ((awayFrom_le (K := L) (F := σ)))
              (Geometry.SimplicialComplex.awayFrom_finite hL σ) hL hp).g ≫
          relativeFaceChainMap ((awayFrom_le (K := L) (F := σ)))
              (Geometry.SimplicialComplex.awayFrom_finite hL σ) hL hp) := by
          rw [hA, Category.assoc]
      _ = (simplicialInclusion (isLowerIn_labelFaces (hL' := hKfin) (hL := hL) hKL hp)
          (isIntervalClosedFamily_labelFaces hp) ≫ faceChainMap (hL := hL) hp) ≫
          relativeSingularChainQuotient _ (ModuleCat.of ℚ ℚ) (spacePair ((awayFrom_le (K := L) (F
              := σ)))) :=
          (whisker_eq _ (simplicialProjection_comp_relativeFaceChainMap _ _ _ _)).trans
            (Category.assoc _ _ _).symm
      _ = faceChainMap (hL := hKfin) hpK ≫
          (((singularChainComplexFunctor (ModuleCat.{0} ℚ)).obj (ModuleCat.of ℚ ℚ)).map
            (TopPair.Hom.fst (facetPairHom hσ)) ≫
          relativeSingularChainQuotient _ (ModuleCat.of ℚ ℚ) (spacePair ((awayFrom_le (K := L) (F
              := σ))))) :=
          (eq_whisker hn _).trans (Category.assoc _ _ _)
      _ = faceChainMap (hL := hKfin) hpK ≫
          (relativeSingularChainQuotient _ (ModuleCat.of ℚ ℚ) (spacePair ((awayFrom_le (K := K) (F
              := σ)))) ≫
          (relativeSingularChainFunctor (ModuleCat.{0} ℚ) (ModuleCat.of ℚ ℚ)).map (facetPairHom
              hσ)) :=
          whisker_eq _ hq.symm
      _ = _ := (Category.assoc _ _ _).symm.trans
          ((eq_whisker (simplicialProjection_comp_relativeFaceChainMap _ _ _ _).symm _).trans
            (Category.assoc _ _ _))
  have hrhs : QuasiIso (θ ≫ relativeFaceChainMap ((awayFrom_le (K := L) (F := σ)))
      (Geometry.SimplicialComplex.awayFrom_finite hL σ) hL hp) := by
    rw [hsq]
    exact quasiIso_comp (hφ := hrelK) (hφ' := quasiIso_facetPairHom hL hσ) _ _
  exact quasiIso_of_comp_left (hφ := quasiIso_of_isIso θ) (hφφ' := hrhs) _ _

/-- The comparison map of the empty complex is a quasi-isomorphism. -/
theorem quasiIso_faceChainMap_of_faces_eq_empty {L : Geometry.SimplicialComplex ℝ E}
    (hL : L.faces.Finite) (hp : ∀ x ∈ L.vertices, p (ι x) = x) (he : L.faces = ∅) :
    QuasiIso (faceChainMap (hL := hL) hp) := by
  have hspace : IsEmpty L.space := by
    rw [Set.isEmpty_coe_sort, Set.eq_empty_iff_forall_notMem]
    intro x hx
    obtain ⟨s, hs, -⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hx
    rw [he] at hs
    exact hs
  have hlab : labelFaces L hL ι = ∅ := by
    ext G
    simp only [mem_labelFaces, Finset.notMem_empty, iff_false, not_exists, not_and]
    intro s hs; rw [he] at hs; exact absurd hs (Set.notMem_empty s)
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  refine IsZero.isIso ?_ ?_ _
  · refine ModuleCat.isZero_of_finrank_eq_zero ?_
    have := finrank_homology_simplicialChainComplex
      (isIntervalClosedFamily_labelFaces (hL := hL) hp) empty_notMem_labelFaces n
    simp only [hlab] at this
    rw [reducedBetti] at this
    simp only [rank_boundaryMatrix_empty, facesOfCard_empty, card_empty, Nat.cast_zero, ite_self,
      sub_zero] at this
    exact_mod_cast this
  · have h0 := isZero_singularChainFunctor_of_isEmpty (ModuleCat.{0} ℚ) (ModuleCat.of ℚ ℚ)
      (TopCat.of L.space)
    have hX : IsZero ((((singularChainComplexFunctor (ModuleCat.{0} ℚ)).obj (ModuleCat.of ℚ ℚ)).obj
      (TopCat.of L.space)).X n) := (HomologicalComplex.eval _ _ n).map_isZero h0
    exact ShortComplex.isZero_homology_of_isZero_X₂ _ hX

/-- The comparison map is a quasi-isomorphism for complexes with at most $n$ faces. -/
theorem quasiIso_faceChainMap_aux (n : ℕ) :
    ∀ (L : Geometry.SimplicialComplex ℝ E) (hL : L.faces.Finite)
      (hp : ∀ x ∈ L.vertices, p (ι x) = x), L.faces.ncard ≤ n →
      QuasiIso (faceChainMap (hL := hL) hp) := by
  induction n with
  | zero =>
    intro L hL hp hn
    refine quasiIso_faceChainMap_of_faces_eq_empty hL hp ?_
    exact (Set.ncard_eq_zero hL).1 (Nat.le_zero.1 hn)
  | succ n ih =>
    intro L hL hp hn
    rcases L.faces.eq_empty_or_nonempty with he | hne
    · exact quasiIso_faceChainMap_of_faces_eq_empty hL hp he
    obtain ⟨s, hs⟩ := hne
    obtain ⟨σ, hσ, -⟩ := exists_mem_facets_superset hL hs
    have hlt : ∀ (M : Geometry.SimplicialComplex ℝ E), M.faces ⊆ L.faces → σ ∉ M.faces →
        M.faces.ncard ≤ n := by
      intro M hM hσM
      have : M.faces.ncard < L.faces.ncard :=
        Set.ncard_lt_ncard (LE.le.ssubset_of_not_superset hM fun h => hσM (h hσ.1)) hL
      omega
    have h₀ := ih (L.awayFrom σ) (Geometry.SimplicialComplex.awayFrom_finite hL σ)
      (fun x hx => hp x (Geometry.SimplicialComplex.vertices_subset_of_faces_subset ((awayFrom_le
          (K := L) (F := σ))) hx))
      (hlt _ ((awayFrom_le (K := L) (F := σ))) fun h => h.2 subset_rfl)
    have hbd := ih ((simplexClosure L hσ.1).awayFrom σ)
      (Geometry.SimplicialComplex.awayFrom_finite (simplexClosure_finite L hσ.1) σ)
      (fun x hx => hp x (Geometry.SimplicialComplex.vertices_subset_of_faces_subset
          (Set.Subset.trans (awayFrom_le (K := _) (F := σ))
        (simplexClosure_faces_subset L hσ.1)) hx))
      (hlt _ (Set.Subset.trans (awayFrom_le (K := _) (F := σ)) (simplexClosure_faces_subset L
          hσ.1))
        fun h => h.2 subset_rfl)
    exact quasiIso_faceChainMap_of_relative ((awayFrom_le (K := L) (F := σ)))
        (Geometry.SimplicialComplex.awayFrom_finite hL σ)
      hL hp h₀ (quasiIso_relativeFaceChainMap_facet hL hσ hp hbd)

/-- **Simplicial and singular chains.** For a geometric simplicial complex $L$ with finitely many
faces in a real normed space and $p$ with $p(\iota(x)) = x$ for every vertex $x$ of $L$, the map
from the rational simplicial chains of the labelled faces of $L$ to the rational singular chains of
$|L|$ sending each face to its affine singular simplex (vertices in increasing label order) is a
quasi-isomorphism. -/
theorem quasiIso_faceChainMap {L : Geometry.SimplicialComplex ℝ E} (hL : L.faces.Finite)
    (hp : ∀ x ∈ L.vertices, p (ι x) = x) : QuasiIso (faceChainMap (hL := hL) hp) :=
  quasiIso_faceChainMap_aux _ L hL hp le_rfl

/-- An inverse of a labelling injective on the vertices recovers each vertex from its label. -/
private theorem leftInvOn_invFunOn_vertices {L : Geometry.SimplicialComplex ℝ E} {ι : E → ℕ} (hι :
    Set.InjOn ι L.vertices) :
    ∀ x ∈ L.vertices, Function.invFunOn ι L.vertices (ι x) = x :=
  fun _ hx => hι.leftInvOn_invFunOn hx

/-- The labelled faces are the images of the faces under the labelling. -/
theorem labelFaces_eq (L : Geometry.SimplicialComplex ℝ E) (hL : L.faces.Finite) (ι : E → ℕ) :
    labelFaces L hL ι = hL.toFinset.image (Finset.image ι) := rfl

/-- **Relative homology of a pair of complexes.** Let $L$ be a geometric simplicial complex with
finitely many faces in a real normed space, $L_0$ a subcomplex and $\iota : E \to \mathbb{N}$
injective on the vertices of $L$, with label schemes $S = \{\emptyset\} \cup \{\iota(s) \mid s \in
L\}$ and $S_0 = \{\emptyset\} \cup \{\iota(s) \mid s \in L_0\}$. For every $i \in \mathbb{N}$,
$\dim_{\mathbb{Q}} H_i(|L|, |L_0|; \mathbb{Q})$ is the relative Betti number of $(S, S_0)$ indexed
by $i + 1$. -/
theorem finrank_relativeSingularHomology {L₀ L : Geometry.SimplicialComplex ℝ E}
    (h : L₀.faces ⊆ L.faces) (hL : L.faces.Finite) {ι : E → ℕ} (hι : Set.InjOn ι L.vertices)
    (n : ℕ) :
    (Module.finrank ℚ ((relativeSingularHomologyFunctor (ModuleCat.{0} ℚ) (ModuleCat.of ℚ ℚ) n).obj
      (spacePair h)) : ℤ) =
      relativeBetti (insert ∅ (hL.toFinset.image (Finset.image ι)))
        (insert ∅ ((hL.subset h).toFinset.image (Finset.image ι))) (n + 1) := by
  have hq := quasiIso_relativeFaceChainMap h (hL.subset h) hL (leftInvOn_invFunOn_vertices hι)
    (quasiIso_faceChainMap _ _) (quasiIso_faceChainMap _ _)
  have := HomologicalComplex.finrank_homology_eq_of_quasiIso
    (relativeFaceChainMap h (hL.subset h) hL (leftInvOn_invFunOn_vertices hι)) n
  have h0 : ∅ ∉ labelFaces L hL ι \ labelFaces L₀ (hL.subset h) ι :=
    fun h' => empty_notMem_labelFaces (mem_sdiff.1 h').1
  have key := finrank_homology_simplicialChainComplex
    ((isLowerIn_labelFaces (hL' := hL.subset h) (hL := hL) h
      (leftInvOn_invFunOn_vertices hι)).isIntervalClosedFamily_sdiff
      (isIntervalClosedFamily_labelFaces (leftInvOn_invFunOn_vertices hι))) h0 n
  rw [relativeBetti, ← labelFaces_eq, ← labelFaces_eq,
    Finset.insert_sdiff_insert, Finset.sdiff_insert_of_notMem empty_notMem_labelFaces, ← key]
  exact_mod_cast this.symm

/-- **Homology of a complex.** Let $L$ be a geometric simplicial complex with finitely many faces in
a real normed space and $\iota : E \to \mathbb{N}$ injective on its vertices. For every
$i \in \mathbb{N}$, $\dim_{\mathbb{Q}} H_i(|L|; \mathbb{Q})$ is the reduced Betti number indexed by
$i + 1$ of the family $\{\iota(s) \mid s \in L\}$ of labelled faces (without the empty face). -/
theorem finrank_singularHomology (L : Geometry.SimplicialComplex ℝ E) (hL : L.faces.Finite)
    {ι : E → ℕ} (hι : Set.InjOn ι L.vertices) (n : ℕ) :
    (Module.finrank ℚ (((singularHomologyFunctor (ModuleCat.{0} ℚ) n).obj (ModuleCat.of ℚ ℚ)).obj
      (TopCat.of L.space)) : ℤ) =
      reducedBetti (hL.toFinset.image (Finset.image ι)) (n + 1) := by
  have hq := quasiIso_faceChainMap hL (leftInvOn_invFunOn_vertices hι)
  have := HomologicalComplex.finrank_homology_eq_of_quasiIso (faceChainMap (hL := hL)
      (leftInvOn_invFunOn_vertices hι)) n
  rw [← labelFaces_eq, ← finrank_homology_simplicialChainComplex
    (isIntervalClosedFamily_labelFaces (leftInvOn_invFunOn_vertices hι)) empty_notMem_labelFaces]
  exact_mod_cast this.symm

/-- **Reduced homology of a complex.** Let $L$ be a geometric simplicial complex with finitely many
faces in a real normed space and $\iota : E \to \mathbb{N}$ injective on its vertices, with label
scheme $S = \{\emptyset\} \cup \{\iota(s) \mid s \in L\}$. For every $i \in \mathbb{N}$, the
reduced rational singular homology of $|L|$ in degree $i$ has dimension `reducedBetti S (i + 1)`:
$\dim_{\mathbb{Q}} \tilde H_i(|L|; \mathbb{Q}) = \dim_{\mathbb{Q}} \tilde H_i(S; \mathbb{Q})$. -/
theorem finrank_reducedSingularHomology (L : Geometry.SimplicialComplex ℝ E)
    (hL : L.faces.Finite) {ι : E → ℕ} (hι : Set.InjOn ι L.vertices) (n : ℕ) :
    (Module.finrank ℚ (reducedSingularHomology (ModuleCat.{0} ℚ) (ModuleCat.of ℚ ℚ) n
      (TopCat.of L.space)) : ℤ) =
      reducedBetti (insert ∅ (hL.toFinset.image (Finset.image ι))) (n + 1) := by
  have herase : (insert ∅ (hL.toFinset.image (Finset.image ι))).erase ∅ =
      hL.toFinset.image (Finset.image ι) :=
    erase_insert (labelFaces_eq L hL ι ▸ empty_notMem_labelFaces)
  rcases n with _ | m
  · rcases L.faces.eq_empty_or_nonempty with he | hne
    · -- the empty complex
      have hspace : IsEmpty L.space := by
        rw [Set.isEmpty_coe_sort, Set.eq_empty_iff_forall_notMem]
        intro x hx
        obtain ⟨s, hs, -⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hx
        rw [he] at hs
        exact hs
      have hfin : hL.toFinset = ∅ := by simpa using he
      have hH0 : IsZero (((singularHomologyFunctor (ModuleCat.{0} ℚ) 0).obj
          (ModuleCat.of ℚ ℚ)).obj (TopCat.of L.space)) := by
        have h0 := isZero_singularChainFunctor_of_isEmpty (ModuleCat.{0} ℚ) (ModuleCat.of ℚ ℚ)
          (TopCat.of L.space)
        have hX : IsZero ((((singularChainComplexFunctor (ModuleCat.{0} ℚ)).obj (ModuleCat.of ℚ
            ℚ)).obj
          (TopCat.of L.space)).X 0) := (HomologicalComplex.eval _ _ 0).map_isZero h0
        exact ShortComplex.isZero_homology_of_isZero_X₂ _ hX
      have hR : IsZero (reducedSingularHomology (ModuleCat.{0} ℚ) (ModuleCat.of ℚ ℚ) 0
          (TopCat.of L.space)) :=
        (IsZero.of_mono (kernel.ι ((singularHomologyAugmentation (ModuleCat.{0} ℚ)
          (ModuleCat.of ℚ ℚ) 0).app (TopCat.of L.space))) hH0).of_iso
          (reducedSingularHomologyObjIso _ _ 0 (TopCat.of L.space))
      have : Subsingleton (reducedSingularHomology (ModuleCat.{0} ℚ) (ModuleCat.of ℚ ℚ) 0
          (TopCat.of L.space)) := ModuleCat.subsingleton_of_isZero hR
      have hf1 : facesOfCard (insert ∅ ∅ : Finset (Finset ℕ)) (0 + 1) = ∅ := by
        ext G
        simp only [facesOfCard, insert_empty_eq, zero_add, mem_filter, mem_singleton,
          notMem_empty, iff_false, not_and]
        rintro rfl
        simp
      have hr0 : (boundaryMatrix (insert ∅ ∅ : Finset (Finset ℕ)) (0 + 1 - 1)).rank = 0 := by
        have : IsEmpty (facesOfCard (insert ∅ ∅ : Finset (Finset ℕ)) (0 + 1 - 1 + 1)) := by
          rw [show 0 + 1 - 1 + 1 = 0 + 1 from rfl, hf1]; infer_instance
        exact le_antisymm ((Matrix.rank_le_card_width _).trans (le_of_eq Fintype.card_eq_zero))
          (Nat.zero_le _)
      have hr1 : (boundaryMatrix (insert ∅ ∅ : Finset (Finset ℕ)) (0 + 1)).rank = 0 := by
        have : IsEmpty (facesOfCard (insert ∅ ∅ : Finset (Finset ℕ)) (0 + 1)) := by
          rw [hf1]; infer_instance
        exact le_antisymm ((Matrix.rank_le_card_height _).trans (le_of_eq Fintype.card_eq_zero))
          (Nat.zero_le _)
      rw [Module.finrank_zero_of_subsingleton, hfin, image_empty, reducedBetti,
        ite_eq_right (by omega), hr0, hr1, hf1]
      simp
    · obtain ⟨σ, hσ⟩ := hne
      obtain ⟨v, hv⟩ := L.nonempty_of_mem_faces hσ
      have hvL : {v} ∈ L.faces :=
        L.down_closed hσ (singleton_subset_iff.2 hv) (singleton_nonempty v)
      have hvs : v ∈ L.space := Geometry.SimplicialComplex.vertices_subset_space hvL
      let b : TopCat.of PUnit.{1} ⟶ TopCat.of L.space :=
        TopCat.ofHom (ContinuousMap.const _ ⟨v, hvs⟩)
      have e := (singularHomologyIsoReducedBiprod (ModuleCat.{0} ℚ) (ModuleCat.of ℚ ℚ) 0 b ≪≫
        ModuleCat.biprodIsoProd _ _).toLinearEquiv
      have hq := quasiIso_faceChainMap hL (leftInvOn_invFunOn_vertices hι)
      have eq := (asIso (HomologicalComplex.homologyMap
        (faceChainMap (hL := hL) (leftInvOn_invFunOn_vertices hι)) 0)).toLinearEquiv
      have : FiniteDimensional ℚ (((singularHomologyFunctor (ModuleCat.{0} ℚ) 0).obj
          (ModuleCat.of ℚ ℚ)).obj (TopCat.of L.space)) := LinearEquiv.finiteDimensional eq
      have : FiniteDimensional ℚ (reducedSingularHomology (ModuleCat.{0} ℚ) (ModuleCat.of ℚ ℚ) 0
          (TopCat.of L.space) × ((singularHomologyFunctor (ModuleCat.{0} ℚ) 0).obj
            (ModuleCat.of ℚ ℚ)).obj (TopCat.of PUnit.{1})) := LinearEquiv.finiteDimensional e
      have : FiniteDimensional ℚ (reducedSingularHomology (ModuleCat.{0} ℚ) (ModuleCat.of ℚ ℚ) 0
          (TopCat.of L.space)) :=
        Module.Finite.of_surjective (LinearMap.fst ℚ _ (((singularHomologyFunctor
          (ModuleCat.{0} ℚ) 0).obj (ModuleCat.of ℚ ℚ)).obj (TopCat.of PUnit.{1})))
          fun x => ⟨(x, 0), rfl⟩
      have : FiniteDimensional ℚ (((singularHomologyFunctor (ModuleCat.{0} ℚ) 0).obj
          (ModuleCat.of ℚ ℚ)).obj (TopCat.of PUnit.{1})) :=
        Module.Finite.of_surjective (LinearMap.snd ℚ (reducedSingularHomology (ModuleCat.{0} ℚ)
          (ModuleCat.of ℚ ℚ) 0 (TopCat.of L.space)) _)
          fun x => ⟨(0, x), rfl⟩
      have h1 := e.finrank_eq
      rw [Module.finrank_prod, (singularHomologyPUnitZeroIso (ModuleCat.{0} ℚ)
        (ModuleCat.of ℚ ℚ)).toLinearEquiv.finrank_eq, Module.finrank_self] at h1
      have h2 := finrank_singularHomology L hL hι 0
      rw [← herase, reducedBetti_erase_empty_one,
        rank_boundaryMatrix_zero_eq_one (mem_insert_self _ _)
          (mem_insert_of_mem (mem_image.2 ⟨{v}, hL.mem_toFinset.2 hvL, image_singleton _ _⟩))]
        at h2
      push_cast at h2
      simp only [Nat.zero_add] at h2 ⊢
      omega
  · have e := ((reducedSingularHomologyFunctorIso (ModuleCat.{0} ℚ) (ModuleCat.of ℚ ℚ) (m + 1)
      (Nat.succ_ne_zero m)).app (TopCat.of L.space)).toLinearEquiv
    rw [e.finrank_eq, ← reducedBetti_erase_empty_of_two_le _ (by omega), herase]
    exact finrank_singularHomology L hL hι (m + 1)

end MathlibExt.AlgebraicTopology.SimplicialComplex
