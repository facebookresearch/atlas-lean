/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.SyntheticDifferentialGeometry.Smooth.CartesianSpace
public import MathlibExt.CategoryTheory.Sites.TrivialCoverEvaluation

/-!
# The reduced smooth Cartesian open site

Generating covers are jointly surjective families of injective smooth local
diffeomorphisms. Pullback refinement is constructed by positive-radius ball
charts and actual smooth local inverses. Compatible maps to a Cartesian space
glue to a globally smooth map, so the generated topology is subcanonical.

Every covering sieve at dimension zero is maximal. This concrete fact allows
the generic sheafification/evaluation comparison to be used at that object.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Set
open scoped ContDiff Manifold

namespace SyntheticDifferentialGeometry.Smooth.CartesianSpace

/-- For Cartesian spaces `X Y Z`, smooth maps `f : X ⟶ Y`, `g : Z ⟶ Y`,
points `y : X.Carrier`, `x : Z.Carrier` with `f y = g x`, and
`IsLocalDiffeomorphAt 𝓘(ℝ, X.Carrier) 𝓘(ℝ, Y.Carrier) ∞ f y`, there exist
`r : ℝ`, `0 < r` and a smooth `q : Z ⟶ X` such that
`ballMap Z x r ≫ g = q ≫ f`. No global injectivity or uniqueness premise is required. -/
lemma exists_ballLift_of_isLocalDiffeomorphAt
    {X Y Z : CartesianSpace} (f : X ⟶ Y) (g : Z ⟶ Y)
    (y : X.Carrier) (x : Z.Carrier) (hxy : f y = g x)
    (hf : IsLocalDiffeomorphAt 𝓘(ℝ, X.Carrier) 𝓘(ℝ, Y.Carrier) ∞ f y) :
    ∃ r : ℝ, 0 < r ∧ ∃ q : Z ⟶ X, ballMap Z x r ≫ g = q ≫ f := by
  have hx : g x ∈ hf.localInverse.source := by
    rw [← hxy]
    exact hf.localInverse_mem_source
  have hopen : IsOpen (g ⁻¹' hf.localInverse.source) :=
    hf.localInverse_open_source.preimage g.contMDiff.continuous
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen x hx
  have hmaps (z : Z.Carrier) : g (ballMap Z x r z) ∈ hf.localInverse.source := by
    apply hball
    rw [← range_ballMap Z x hr]
    exact ⟨z, rfl⟩
  let q : Z ⟶ X :=
    ⟨hf.localInverse ∘ fun z ↦ g (ballMap Z x r z),
      (hf.contMDiffOn_localInverse.contDiffOn.comp_contDiff
        (g.contMDiff.contDiff.comp (ballMap Z x r).contMDiff.contDiff) hmaps).contMDiff⟩
  refine ⟨r, hr, q, ?_⟩
  apply ContMDiffMap.ext
  intro z
  exact (hf.localInverse_right_inv (hmaps z)).symm

/-- For `X : CartesianSpace`, a presieve `S` is a smooth-open cover when every
member `f : Y ⟶ X` is an injective smooth local diffeomorphism and
`⋃ Y f (_ : S f), Set.range f = Set.univ` in `X.Carrier`. -/
def IsOpenCovering {X : CartesianSpace} (S : Presieve X) : Prop :=
  (∀ (Y : CartesianSpace) (f : Y ⟶ X), S f → IsSmoothOpenEmbedding f) ∧
    ⋃ (Y : CartesianSpace) (f : Y ⟶ X) (_ : S f), Set.range f = Set.univ

/-- For `X : CartesianSpace`, `S : Presieve X`, `hS : IsOpenCovering S` and
`x : X.Carrier`, there exist `Y`, `f : Y ⟶ X` with `S f`, and `y : Y.Carrier`
such that `f y = x`. -/
lemma IsOpenCovering.exists_preimage {X : CartesianSpace} {S : Presieve X}
    (hS : IsOpenCovering S) (x : X.Carrier) :
    ∃ Y, ∃ f : Y ⟶ X, S f ∧ ∃ y, f y = x := by
  have hx : x ∈ ⋃ (Y : CartesianSpace) (f : Y ⟶ X) (_ : S f), Set.range f := by
    rw [hS.2]
    exact Set.mem_univ x
  simp only [Set.mem_iUnion, Set.mem_range] at hx
  obtain ⟨Y, f, hf, y, hy⟩ := hx
  exact ⟨Y, f, hf, y, hy⟩

/-- For Cartesian spaces `X Y`, `g : Y ⟶ X` and `S : Presieve X`, the presieve
on `Y` whose members `u : Z ⟶ Y` are smooth open embeddings with a smooth
factorization `u ≫ g = q ≫ e` for some `e : W ⟶ X` with `S e` and `q : Z ⟶ W`.
No covering assumption on `S` is needed to define this refinement. -/
def openCoverRefinement {X Y : CartesianSpace} (g : Y ⟶ X) (S : Presieve X) :
    Presieve Y :=
  fun Z u ↦ IsSmoothOpenEmbedding u ∧
    ∃ W, ∃ e : W ⟶ X, S e ∧ ∃ q : Z ⟶ W, u ≫ g = q ≫ e

/-- For Cartesian spaces `X Y`, `g : Y ⟶ X`, `S : Presieve X` and
`hS : IsOpenCovering S`, `openCoverRefinement g S` is a smooth-open cover of `Y`.
Every member retains its factorization through a member of `S`; every point is
covered by a positive-radius ball chart. -/
lemma openCoverRefinement_isOpenCovering {X Y : CartesianSpace}
    (g : Y ⟶ X) (S : Presieve X) (hS : IsOpenCovering S) :
    IsOpenCovering (openCoverRefinement g S) := by
  refine ⟨fun _ _ hu ↦ hu.1, iUnion_eq_univ_iff.mpr fun x ↦ ?_⟩
  obtain ⟨W, e, he, y, hy⟩ := hS.exists_preimage (g x)
  obtain ⟨r, hr, q, hq⟩ := exists_ballLift_of_isLocalDiffeomorphAt
    e g y x hy ((hS.1 W e he).2 y)
  have hu : openCoverRefinement g S (ballMap Y x r) :=
    ⟨ballMap_isSmoothOpenEmbedding Y x hr, W, e, he, q, hq⟩
  refine ⟨Y, mem_iUnion₂.mpr ⟨ballMap Y x r, hu, ?_⟩⟩
  exact ⟨0, ballMap_zero Y x r⟩

/-- The coverage on `CartesianSpace` with `S ∈ openCoverCoverage X` precisely
when `IsOpenCovering S`. For `g : Y ⟶ X`, its refinement is
`openCoverRefinement g S`, with squares `u ≫ g = q ≫ e` over members `e` of `S`.
No `HasPullbacks CartesianSpace` instance is assumed. -/
def openCoverCoverage : Coverage CartesianSpace where
  coverings X := {S | IsOpenCovering S}
  pullback X Y g S hS := by
    refine ⟨openCoverRefinement g S, openCoverRefinement_isOpenCovering g S hS, ?_⟩
    intro Z u hu
    obtain ⟨_, W, e, he, q, hq⟩ := hu
    exact ⟨W, q, e, he, hq.symm⟩

/-- The Grothendieck topology `openCoverCoverage.toGrothendieck` on Cartesian
spaces, generated by jointly surjective families of injective smooth local diffeomorphisms. -/
def openCoverTopology : GrothendieckTopology CartesianSpace :=
  openCoverCoverage.toGrothendieck

/-- For any index type `ι`, `U : ι → CartesianSpace`, `X : CartesianSpace` and
maps `p i : U i ⟶ X`, if each `p i` is a smooth open embedding and
`∀ x : X.Carrier, ∃ i, ∃ y : (U i).Carrier, p i y = x`, then
`Presieve.ofArrows U p ∈ openCoverCoverage X`. No smallness or finiteness bound on `ι`
is required. -/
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
    refine ⟨U i, mem_iUnion₂.mpr ⟨p i, Presieve.ofArrows.mk i, ?_⟩⟩
    exact ⟨y, hy⟩

/-- For `X : CartesianSpace` and `r : ℝ` with `0 < r`, the family
`ballMap X x r : X ⟶ X`, indexed by every `x : X.Carrier`, is a smooth-open
generating cover: its presieve of arrows belongs to `openCoverCoverage X`. -/
lemma ballFamily_mem_openCoverCoverage (X : CartesianSpace) {r : ℝ} (hr : 0 < r) :
    Presieve.ofArrows (fun _ : X.Carrier ↦ X) (fun x ↦ ballMap X x r) ∈
      openCoverCoverage X :=
  ofArrows_mem_openCoverCoverage _ _ (fun x ↦ ballMap_isSmoothOpenEmbedding X x hr)
    (fun x ↦ ⟨x, 0, ballMap_zero X x r⟩)

private structure OpenCoverPoint {X : CartesianSpace} (S : Presieve X) (x : X.Carrier) where
  domain : CartesianSpace
  map : domain ⟶ X
  mem : S map
  preimage : domain.Carrier
  map_preimage : map preimage = x

private def chooseOpenCoverPoint {X : CartesianSpace} (S : Presieve X)
    (hS : IsOpenCovering S) (x : X.Carrier) : OpenCoverPoint S x :=
  Classical.choice (by
    obtain ⟨Y, f, hf, y, hy⟩ := hS.exists_preimage x
    exact ⟨⟨Y, f, hf, y, hy⟩⟩)

private def gluedValue {P X : CartesianSpace} (S : Presieve X)
    (hS : IsOpenCovering S) (family : Presieve.FamilyOfElements (yoneda.obj P) S)
    (x : X.Carrier) : P.Carrier :=
  let c := chooseOpenCoverPoint S hS x
  (show c.domain ⟶ P from family c.map c.mem) c.preimage

private lemma gluedValue_eq {P X : CartesianSpace} (S : Presieve X)
    (hS : IsOpenCovering S) (family : Presieve.FamilyOfElements (yoneda.obj P) S)
    (hfamily : family.Compatible) {Y : CartesianSpace} (f : Y ⟶ X) (hf : S f)
    (y : Y.Carrier) :
    gluedValue S hS family (f y) = (show Y ⟶ P from family f hf) y := by
  let c := chooseOpenCoverPoint S hS (f y)
  have hcomp : constant 0 c.domain c.preimage ≫ c.map = constant 0 Y y ≫ f := by
    apply ContMDiffMap.ext
    intro z
    exact c.map_preimage
  have hcompat := hfamily (constant 0 c.domain c.preimage) (constant 0 Y y)
    c.mem hf hcomp
  have hpoint := ConcreteCategory.congr_hom hcompat (0 : (0 : CartesianSpace).Carrier)
  exact hpoint

private def gluedMap {P X : CartesianSpace} (S : Presieve X)
    (hS : IsOpenCovering S) (family : Presieve.FamilyOfElements (yoneda.obj P) S)
    (hfamily : family.Compatible) : X ⟶ P :=
  ⟨gluedValue S hS family, (show ContDiff ℝ ∞ (gluedValue S hS family) from by
    rw [contDiff_iff_contDiffAt]
    intro x
    let c := chooseOpenCoverPoint S hS x
    let hlocal := (hS.1 c.domain c.map c.mem).2 c.preimage
    have hinv : ContDiffAt ℝ ∞ hlocal.localInverse x := by
      simpa only [c.map_preimage] using hlocal.contMDiffAt_localInverse.contDiffAt
    have hsmooth : ContDiffAt ℝ ∞
        (fun z ↦ (show c.domain ⟶ P from family c.map c.mem) (hlocal.localInverse z)) x :=
      (show c.domain ⟶ P from family c.map c.mem).contMDiff.contDiff.contDiffAt.comp x hinv
    apply hsmooth.congr_of_eventuallyEq
    filter_upwards [hlocal.localInverse_open_source.mem_nhds (by
      simpa only [c.map_preimage] using hlocal.localInverse_mem_source)] with z hz
    calc
      gluedValue S hS family z = gluedValue S hS family (c.map (hlocal.localInverse z)) :=
        congrArg (gluedValue S hS family) (hlocal.localInverse_right_inv hz).symm
      _ = _ := gluedValue_eq S hS family hfamily c.map c.mem (hlocal.localInverse z)).contMDiff⟩

/-- For Cartesian spaces `P X` and `S : Presieve X` with
`S ∈ openCoverCoverage X`, the representable `yoneda.obj P` satisfies the sheaf
condition on `S`: every compatible family of smooth maps from the domains of
members of `S` to `P` is the restriction of a unique smooth map `X ⟶ P`. -/
lemma openCoverGenerator_isSheafFor_representable (P : CartesianSpace)
    {X : CartesianSpace} (S : Presieve X) (hS : S ∈ openCoverCoverage X) :
    S.IsSheafFor (yoneda.obj P) := by
  intro family hfamily
  refine ⟨gluedMap S hS family hfamily, ?_, ?_⟩
  · intro Y f hf
    apply ContMDiffMap.ext
    intro y
    exact gluedValue_eq S hS family hfamily f hf y
  · intro q hq
    apply ContMDiffMap.ext
    intro x
    let c := chooseOpenCoverPoint S hS x
    have hrestrict := ConcreteCategory.congr_hom (hq c.map c.mem) c.preimage
    change (show X ⟶ P from q) x = gluedValue S hS family x
    rw [← c.map_preimage]
    exact hrestrict.trans (gluedValue_eq S hS family hfamily c.map c.mem c.preimage).symm

/-- The topology `openCoverTopology` on `CartesianSpace` is subcanonical: each
representable presheaf `yoneda.obj P` is a sheaf for this topology. -/
instance : openCoverTopology.Subcanonical := by
  apply GrothendieckTopology.Subcanonical.of_isSheaf_yoneda_obj
  intro P
  rw [openCoverTopology, Presieve.isSheaf_coverage]
  intro X S hS
  exact openCoverGenerator_isSheafFor_representable P S hS

/-- At the dimension-zero Cartesian space, every sieve `S` covering for
`openCoverTopology` equals `⊤`; equivalently, this topology has
`IsCoverTrivialAt (0 : CartesianSpace)`. -/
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
