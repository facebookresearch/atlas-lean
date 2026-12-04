/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Geometry.SyntheticDifferentialGeometry.Smooth.CartesianSpace
public import MathlibExt.CategoryTheory.Sites.RegularMapDescent
public import MathlibExt.CategoryTheory.Sites.TrivialCoverEvaluation

/-!
# The reduced smooth Cartesian open site

Generating covers are jointly surjective families of injective smooth local diffeomorphisms.
Positive-radius ball charts give a neighborhood basis, and inverse composition preserves smooth
maps into open ranges. This presents the Cartesian site to the general regular-map descent
framework. The objects are ordinary real Cartesian spaces without infinitesimal thickenings.
Every covering sieve at dimension zero is maximal.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Set
open scoped ContDiff Manifold

namespace SyntheticDifferentialGeometry.Smooth.CartesianSpace

/-- For smooth Cartesian maps `f : X ⟶ Y`, `g : Z ⟶ Y`, points `y`, `x` with `f y = g x`,
and a local smooth diffeomorphism `f` at `y`, there are `r > 0` and a smooth map `q` with
`ballMap Z x r ≫ g = q ≫ f`. No global injectivity or uniqueness premise is required. -/
lemma exists_ballLift_of_isLocalDiffeomorphAt
    {X Y Z : CartesianSpace} (f : X ⟶ Y) (g : Z ⟶ Y)
    (y : X.Carrier) (x : Z.Carrier) (hxy : f y = g x)
    (hf : IsLocalDiffeomorphAt 𝓘(ℝ, X.Carrier) 𝓘(ℝ, Y.Carrier) ∞ f y) :
    ∃ r : ℝ, 0 < r ∧ ∃ q : Z ⟶ X, ballMap Z x r ≫ g = q ≫ f := by
  obtain ⟨r, hr, q, hq⟩ := hf.exists_ballLift g x hxy
  exact ⟨r, hr, q, ContMDiffMap.ext hq⟩

/-- The underlying-space functor takes a Cartesian space to its Euclidean carrier and a smooth
map to its continuous point function. -/
abbrev toTopCat : CartesianSpace ⥤ TopCat where
  obj X := TopCat.of X.Carrier
  map f := TopCat.ofHom ⟨f, f.contMDiff.continuous⟩

instance : toTopCat.Faithful where
  map_injective {X Y} _ _ h := ContMDiffMap.ext fun x ↦
    congrArg (fun k : TopCat.of X.Carrier ⟶ TopCat.of Y.Carrier ↦ k x) h

/-- Smooth Cartesian maps as a spatial regularity theory. Distinguished embeddings are injective
smooth local diffeomorphisms; positive-radius ball maps form its basis. Regularity is intrinsic
`ContMDiff ∞`, and every selected point function is realized by its bundled smooth map. -/
def localMapStructure : LocalMapStructure toTopCat where
  IsRegular := fun {X Y} f ↦ ContMDiff 𝓘(ℝ, X.Carrier) 𝓘(ℝ, Y.Carrier) ∞ f
  map_regular f := f.contMDiff
  ofRegular f hf := ⟨f, hf⟩
  map_ofRegular _ _ _ := rfl
  OpenEmbeddings := fun _ _ f ↦ IsSmoothOpenEmbedding f
  open_embedding f hf := by
    let e := Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
      f.contMDiff.continuous hf.1 hf.2.isOpenMap
    refine ⟨e, fun g hg ↦ ?_⟩
    have h := (hf.2.contMDiffOn_invFun_range hf.1).comp_contMDiff g.contMDiff hg
    apply h.congr
    intro x
    apply hf.1
    exact (congrArg Subtype.val (e.toHomeomorph.apply_symm_apply ⟨g x, hg x⟩)).trans
      (Function.invFun_eq (hg x)).symm
  Basis := MorphismProperty.ofHoms (fun d :
    (Σ (X : CartesianSpace) (_x : X.Carrier), {r : ℝ // 0 < r}) ↦
      ballMap d.1 d.2.1 d.2.2.1)
  basis_open f hf := by
    obtain ⟨⟨X, x, r, hr⟩⟩ := hf
    exact ballMap_isSmoothOpenEmbedding X x hr
  basis_neighborhood X s hs x hx := by
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hs x hx
    refine ⟨X, ballMap X x r, MorphismProperty.ofHoms.mk
      (⟨X, x, r, hr⟩ : Σ (Y : CartesianSpace) (_y : Y.Carrier), {r : ℝ // 0 < r}),
      ⟨0, ballMap_zero X x r⟩, ?_⟩
    change Set.range (ballMap X x r) ⊆ s
    rwa [range_ballMap X x hr]
  local_regular f hlocal := by
    intro x
    obtain ⟨U, k, ⟨⟨X, c, r, hr⟩⟩, ⟨y, hy⟩, hreg⟩ := hlocal x
    have hy' : ballMap X c r y = x := hy
    let h := (ballMap_isSmoothOpenEmbedding X c hr).2 y
    have hinv : ContMDiffAt 𝓘(ℝ, X.Carrier) 𝓘(ℝ, X.Carrier) ∞ h.localInverse x :=
      hy' ▸ h.contMDiffAt_localInverse
    have hcomp := hreg.contMDiffAt.comp x hinv
    apply hcomp.congr_of_eventuallyEq
    refine Filter.eventuallyEq_of_mem (h.localInverse_open_source.mem_nhds ?_) ?_
    · exact hy' ▸ h.localInverse_mem_source
    · intro z hz
      exact (congrArg f (h.localInverse_right_inv hz)).symm

/-- A Cartesian smooth-open cover consists of injective smooth local diffeomorphisms whose
ranges jointly cover the carrier of the target. -/
def IsOpenCovering {X : CartesianSpace} (S : Presieve X) : Prop :=
  (∀ (Y : CartesianSpace) (f : Y ⟶ X), S f → IsSmoothOpenEmbedding f) ∧
    ⋃ (Y : CartesianSpace) (f : Y ⟶ X) (_ : S f), Set.range f = Set.univ

/-- Every point of a Cartesian smooth-open cover has a preimage under a member of the cover. -/
lemma IsOpenCovering.exists_preimage {X : CartesianSpace} {S : Presieve X}
    (hS : IsOpenCovering S) (x : X.Carrier) :
    ∃ Y, ∃ f : Y ⟶ X, S f ∧ ∃ y, f y = x := by
  have hx : x ∈ ⋃ (Y : CartesianSpace) (f : Y ⟶ X) (_ : S f), Set.range f := by
    rw [hS.2]
    exact Set.mem_univ x
  simp only [Set.mem_iUnion, Set.mem_range] at hx
  obtain ⟨Y, f, hf, y, hy⟩ := hx
  exact ⟨Y, f, hf, y, hy⟩

private lemma cover_iff_generic {X : CartesianSpace} (S : Presieve X) :
    IsOpenCovering S ↔ localMapStructure.IsOpenCovering S := by
  constructor
  · intro hS
    constructor
    · apply (Presieve.mem_comap_jointlySurjectivePrecoverage_iff
        (toTopCat ⋙ forget TopCat)).mpr
      intro x
      obtain ⟨Y, f, hf, y, hy⟩ := hS.exists_preimage x
      exact ⟨Y, f, hf, y, hy⟩
    · intro Y f hf
      exact hS.1 Y f hf
  · intro hS
    refine ⟨fun Y f hf ↦ hS.2 hf, iUnion_eq_univ_iff.mpr fun x ↦ ?_⟩
    obtain ⟨Y, f, hf, y, hy⟩ := localMapStructure.cover_surjective hS x
    exact ⟨Y, mem_iUnion₂.mpr ⟨f, hf, y, hy⟩⟩

/-- The refinement of `S` along `g` consists of smooth open embeddings `u` for which
`u ≫ g = q ≫ e` for some member `e` of `S` and some smooth map `q`. -/
def openCoverRefinement {X Y : CartesianSpace} (g : Y ⟶ X) (S : Presieve X) : Presieve Y :=
  fun Z u ↦ IsSmoothOpenEmbedding u ∧
    ∃ W, ∃ e : W ⟶ X, S e ∧ ∃ q : Z ⟶ W, u ≫ g = q ≫ e

private lemma refinement_eq_generic {X Y : CartesianSpace} (g : Y ⟶ X) (S : Presieve X) :
    openCoverRefinement g S = localMapStructure.pullbackRefinement S g := by
  funext Z u
  apply propext
  constructor
  · rintro ⟨hu, W, e, he, q, hq⟩
    exact ⟨hu, W, q, e, he, hq.symm⟩
  · rintro ⟨hu, W, q, e, he, hq⟩
    exact ⟨hu, W, e, he, q, hq.symm⟩

/-- Refinement of a Cartesian smooth-open cover along any smooth map is again a smooth-open
cover, with each member retaining its factorization through the original cover. -/
lemma openCoverRefinement_isOpenCovering {X Y : CartesianSpace}
    (g : Y ⟶ X) (S : Presieve X) (hS : IsOpenCovering S) :
    IsOpenCovering (openCoverRefinement g S) := by
  apply (cover_iff_generic _).mpr
  rw [refinement_eq_generic]
  exact localMapStructure.pullbackRefinement_covering ((cover_iff_generic S).mp hS) g

/-- The coverage whose generating families are Cartesian smooth-open covers. Its base-change
witness along `g` is `openCoverRefinement g S`; no site-wide pullbacks are assumed. -/
def openCoverCoverage : Coverage CartesianSpace where
  coverings X := {S | IsOpenCovering S}
  pullback X Y g S hS := by
    refine ⟨openCoverRefinement g S, openCoverRefinement_isOpenCovering g S hS, ?_⟩
    intro Z u hu
    obtain ⟨_, W, e, he, q, hq⟩ := hu
    exact ⟨W, q, e, he, hq.symm⟩

/-- The Grothendieck topology generated by jointly surjective families of injective smooth local
Cartesian diffeomorphisms. -/
def openCoverTopology : GrothendieckTopology CartesianSpace := openCoverCoverage.toGrothendieck

/-- A family of smooth open embeddings jointly surjective on points generates a Cartesian
smooth-open cover, with arbitrary index type and no finiteness bound. -/
lemma ofArrows_mem_openCoverCoverage
    {ι : Type*} (U : ι → CartesianSpace) {X : CartesianSpace}
    (p : (i : ι) → U i ⟶ X)
    (hopen : ∀ i, IsSmoothOpenEmbedding (p i))
    (hjoint : ∀ x : X.Carrier, ∃ i, ∃ y : (U i).Carrier, p i y = x) :
    Presieve.ofArrows U p ∈ openCoverCoverage X := by
  refine ⟨?_, iUnion_eq_univ_iff.mpr fun x ↦ ?_⟩
  · rintro Y f ⟨i⟩
    exact hopen i
  · obtain ⟨i, y, hy⟩ := hjoint x
    exact ⟨U i, mem_iUnion₂.mpr ⟨p i, Presieve.ofArrows.mk i, y, hy⟩⟩

/-- For `r > 0`, the ball charts of radius `r`, indexed by every center, form a Cartesian
smooth-open generating cover. -/
lemma ballFamily_mem_openCoverCoverage (X : CartesianSpace) {r : ℝ} (hr : 0 < r) :
    Presieve.ofArrows (fun _ : X.Carrier ↦ X) (fun x ↦ ballMap X x r) ∈ openCoverCoverage X :=
  ofArrows_mem_openCoverCoverage _ _ (fun x ↦ ballMap_isSmoothOpenEmbedding X x hr)
    (fun x ↦ ⟨x, 0, ballMap_zero X x r⟩)

/-- Every represented Cartesian presheaf has a unique smooth amalgamation on each Cartesian
smooth-open generating cover. -/
lemma openCoverGenerator_isSheafFor_representable (P : CartesianSpace)
    {X : CartesianSpace} (S : Presieve X) (hS : S ∈ openCoverCoverage X) :
    S.IsSheafFor (yoneda.obj P) :=
  localMapStructure.isSheafFor (localMapStructure.yonedaFunctionData P)
    ((cover_iff_generic S).mp hS)

private lemma coverage_eq_generic : openCoverCoverage = localMapStructure.openCoverage := by
  ext X S
  exact cover_iff_generic S

/-- The Cartesian smooth-open topology is subcanonical: each represented Cartesian presheaf
is a sheaf for this topology. -/
instance : openCoverTopology.Subcanonical := by
  rw [openCoverTopology, coverage_eq_generic]
  exact localMapStructure.openTopology_subcanonical

/-- Every covering sieve of the dimension-zero Cartesian space is maximal. -/
lemma zero_isCoverTrivialAt : openCoverTopology.IsCoverTrivialAt (0 : CartesianSpace) := by
  apply Coverage.toGrothendieck_isCoverTrivialAt_of_generate_eq_top
  intro S hS
  obtain ⟨X, f, hf, x, _⟩ := (show IsOpenCovering S from hS).exists_preimage 0
  have hid : constant 0 X x ≫ f = 𝟙 (0 : CartesianSpace) := by
    apply ContMDiffMap.ext
    intro z
    exact Subsingleton.elim _ _
  apply (Sieve.id_mem_iff_eq_top).1
  rw [← hid]
  exact (Sieve.generate S).downward_closed (Sieve.le_generate S X f hf) (constant 0 X x)

end SyntheticDifferentialGeometry.Smooth.CartesianSpace
