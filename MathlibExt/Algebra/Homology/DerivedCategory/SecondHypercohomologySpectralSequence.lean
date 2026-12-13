/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Triangulated.TStructure.SpectralObject
public import Mathlib.Algebra.Homology.SpectralObject.FirstPage
public import MathlibExt.Algebra.Homology.SpectralObjectPageMap
public import
  MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusHorizontalTruncation
public import MathlibExt.Algebra.Homology.GenericSpectralSequenceMapCompatibility

meta import Lean.Elab.Tactic.Omega

/-!
# The second hypercohomology spectral sequence

Let `F : C ⥤ D` be additive and left exact between abelian categories, with
enough injectives in `C`. Apply the homological functor
`R⁺F ⋙ H⁰` to the spectral object of the canonical t-structure on `D⁺(C)`.
The native recipe `coreE₂Cohomological` starts at page two and has differential
`(p, q) → (p + r, q + 1 - r)`. Its page-two object is
`RᵖF(HᑫK)` for `p : ℕ`; negative derived indices give zero objects.

The spectral object and its maps use the original truncation triangles. No
Cartan--Eilenberg resolution or supplied comparison is involved. The lower
support of a bounded-below input is retained on every page.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows

universe uC vC wC uD vD wD

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasDerivedCategory.{wC} C]
variable {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
variable [EnoughInjectives C] (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]

/-- The Postnikov spectral object, mapped by the actual bounded-below derived functor. -/
def secondHypercohomologySpectralObjectFunctor :
    DerivedCategory.Plus C ⥤ Abelian.SpectralObject D EInt :=
  (DerivedCategory.Plus.TStructure.t (C := C)).spectralObjectFunctor ⋙
    Triangulated.SpectralObject.mapHomologicalFunctorFunctor
      (F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor D 0) EInt

/-- The spectral object of the original derived complex. -/
abbrev secondHypercohomologySpectralObject (K : DerivedCategory.Plus C) :
    Abelian.SpectralObject D EInt :=
  (secondHypercohomologySpectralObjectFunctor F).obj K

/-- The native second-page cohomological spectral sequence, with both indices integral. -/
abbrev secondHypercohomologySpectralSequence (K : DerivedCategory.Plus C) :
    SpectralSequence D (fun r => ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)) 2 :=
  (secondHypercohomologySpectralObject F K).E₂SpectralSequence

/-- The same Postnikov construction is functorial as a native spectral sequence. -/
def secondHypercohomologySpectralSequenceFunctor :
    DerivedCategory.Plus C ⥤
      SpectralSequence D (fun r => ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)) 2 :=
  secondHypercohomologySpectralObjectFunctor F ⋙
    Abelian.SpectralObject.spectralObjectSpectralSequenceFunctor
      Abelian.SpectralObject.coreE₂Cohomological

/-- The original input morphism induces the native map on every page. -/
def secondHypercohomologyPageMap {K L : DerivedCategory.Plus C} (f : K ⟶ L)
    (r : ℤ) (hr : 2 ≤ r) :
    (secondHypercohomologySpectralSequence F K).page r hr ⟶
      (secondHypercohomologySpectralSequence F L).page r hr :=
  ((secondHypercohomologySpectralObjectFunctor F).map f).spectralSequencePageMap
    Abelian.SpectralObject.coreE₂Cohomological r hr

/-- The full sequence map has exactly these original fixed-page maps. -/
theorem secondHypercohomologySpectralSequenceFunctor_map_hom
    {K L : DerivedCategory.Plus C} (f : K ⟶ L) (r : ℤ) (hr : 2 ≤ r) :
    ((secondHypercohomologySpectralSequenceFunctor F).map f).hom r hr =
      secondHypercohomologyPageMap F f r hr := rfl

/-- Shifting the single cohomology object computes its actual ordinary derived functor.
The native shift sequences fix both the degree and the sign conventions. -/
def shiftedSingleRightDerivedIso (p : ℕ) (q : ℤ) :
    DerivedCategory.Plus.singleFunctor C q ⋙ F.rightDerivedFunctorPlus ⋙
        DerivedCategory.Plus.homologyFunctor D ((p : ℤ) + q) ≅ F.rightDerived p := by
  let H := F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor D 0
  exact isoWhiskerLeft (DerivedCategory.Plus.singleFunctor C q)
      (H.shiftIso q (p : ℤ) ((p : ℤ) + q) (by omega)).symm ≪≫
    (Functor.associator (DerivedCategory.Plus.singleFunctor C q)
      (shiftFunctor (DerivedCategory.Plus C) q) (H.shift (p : ℤ))).symm ≪≫
    isoWhiskerRight
      ((DerivedCategory.Plus.singleFunctors C).shiftIso q 0 q (add_zero q))
      (H.shift (p : ℤ)) ≪≫ F.rightDerivedFunctorPlusSingleIso p

/-- Page two is the actual `RᵖF(HᑫK)`, using the canonical truncation-single comparison. -/
def secondHypercohomologyPageTwoIso (K : DerivedCategory.Plus C) (p : ℕ) (q : ℤ) :
    ((secondHypercohomologySpectralSequence F K).page 2).X ((p : ℤ), q) ≅
      (F.rightDerived p).obj ((DerivedCategory.Plus.homologyFunctor C q).obj K) := by
  let Y := secondHypercohomologySpectralObject F K
  let H := F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor D 0
  exact Y.spectralSequenceFirstPageXIso Abelian.SpectralObject.coreE₂Cohomological
      ((p : ℤ), q) (q : EInt) ((q + 1 : ℤ) : EInt) rfl rfl ((p : ℤ) + q) rfl ≪≫
    (H.shift ((p : ℤ) + q)).mapIso
      ((DerivedCategory.Plus.truncGELTIsoHomologyFunctorCompSingleFunctor q).app K) ≪≫
    (shiftedSingleRightDerivedIso F p q).app
      ((DerivedCategory.Plus.homologyFunctor C q).obj K)

/-- The page-two reader preserves the original input morphism and actual
cohomology-sheaf map. -/
unseal Abelian.SpectralObject.spectralSequence in
@[reassoc]
theorem secondHypercohomologyPageTwoIso_naturality
    {K L : DerivedCategory.Plus C} (f : K ⟶ L) (p : ℕ) (q : ℤ) :
    (secondHypercohomologyPageMap F f 2 le_rfl).f ((p : ℤ), q) ≫
        (secondHypercohomologyPageTwoIso F L p q).hom =
      (secondHypercohomologyPageTwoIso F K p q).hom ≫
        (F.rightDerived p).map ((DerivedCategory.Plus.homologyFunctor C q).map f) := by
  let Y := secondHypercohomologySpectralObject F K
  let Z := secondHypercohomologySpectralObject F L
  let φ := (secondHypercohomologySpectralObjectFunctor F).map f
  let H := F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor D 0
  let t := DerivedCategory.Plus.TStructure.t (C := C)
  let aK := Y.spectralSequenceFirstPageXIso Abelian.SpectralObject.coreE₂Cohomological
    ((p : ℤ), q) (q : EInt) ((q + 1 : ℤ) : EInt) rfl rfl ((p : ℤ) + q) rfl
  let aL := Z.spectralSequenceFirstPageXIso Abelian.SpectralObject.coreE₂Cohomological
    ((p : ℤ), q) (q : EInt) ((q + 1 : ℤ) : EInt) rfl rfl ((p : ℤ) + q) rfl
  let bK := (H.shift ((p : ℤ) + q)).mapIso
    ((DerivedCategory.Plus.truncGELTIsoHomologyFunctorCompSingleFunctor q).app K)
  let bL := (H.shift ((p : ℤ) + q)).mapIso
    ((DerivedCategory.Plus.truncGELTIsoHomologyFunctorCompSingleFunctor q).app L)
  let cK := (shiftedSingleRightDerivedIso F p q).app
    ((DerivedCategory.Plus.homologyFunctor C q).obj K)
  let cL := (shiftedSingleRightDerivedIso F p q).app
    ((DerivedCategory.Plus.homologyFunctor C q).obj L)
  have ha : (secondHypercohomologyPageMap F f 2 le_rfl).f ((p : ℤ), q) ≫ aL.hom =
      aK.hom ≫ (H.shift ((p : ℤ) + q)).map ((t.truncGELT q (q + 1)).map f) := by
    exact Abelian.SpectralObject.Hom.pageMapComponent_spectralSequenceFirstPageXIso_hom
      φ Abelian.SpectralObject.coreE₂Cohomological ((p : ℤ), q)
      (q : EInt) ((q + 1 : ℤ) : EInt) rfl rfl
      ((p : ℤ) + q - 1) ((p : ℤ) + q) ((p : ℤ) + q + 1) rfl (by omega) rfl
  have hb : (H.shift ((p : ℤ) + q)).map ((t.truncGELT q (q + 1)).map f) ≫ bL.hom =
      bK.hom ≫ (H.shift ((p : ℤ) + q)).map
        ((DerivedCategory.Plus.singleFunctor C q).map
          ((DerivedCategory.Plus.homologyFunctor C q).map f)) :=
    (isoWhiskerRight (DerivedCategory.Plus.truncGELTIsoHomologyFunctorCompSingleFunctor q)
      (H.shift ((p : ℤ) + q))).hom.naturality f
  have hc : (H.shift ((p : ℤ) + q)).map
        ((DerivedCategory.Plus.singleFunctor C q).map
          ((DerivedCategory.Plus.homologyFunctor C q).map f)) ≫ cL.hom =
      cK.hom ≫ (F.rightDerived p).map ((DerivedCategory.Plus.homologyFunctor C q).map f) :=
    (shiftedSingleRightDerivedIso F p q).hom.naturality
      ((DerivedCategory.Plus.homologyFunctor C q).map f)
  change (secondHypercohomologyPageMap F f 2 le_rfl).f ((p : ℤ), q) ≫
      (aL.hom ≫ bL.hom ≫ cL.hom) = (aK.hom ≫ bK.hom ≫ cK.hom) ≫
      (F.rightDerived p).map ((DerivedCategory.Plus.homologyFunctor C q).map f)
  have sa : CommSq aK.hom ((secondHypercohomologyPageMap F f 2 le_rfl).f ((p : ℤ), q))
      ((H.shift ((p : ℤ) + q)).map ((t.truncGELT q (q + 1)).map f)) aL.hom := ⟨ha.symm⟩
  have sb : CommSq bK.hom ((H.shift ((p : ℤ) + q)).map ((t.truncGELT q (q + 1)).map f))
      ((H.shift ((p : ℤ) + q)).map ((DerivedCategory.Plus.singleFunctor C q).map
        ((DerivedCategory.Plus.homologyFunctor C q).map f))) bL.hom := ⟨hb.symm⟩
  have sc : CommSq cK.hom ((H.shift ((p : ℤ) + q)).map
      ((DerivedCategory.Plus.singleFunctor C q).map
        ((DerivedCategory.Plus.homologyFunctor C q).map f)))
      ((F.rightDerived p).map ((DerivedCategory.Plus.homologyFunctor C q).map f)) cL.hom :=
    ⟨hc.symm⟩
  exact (sa.horiz_comp (sb.horiz_comp sc)).w.symm

/-- The full vertical truncation map, expressed in this spectral sequence's
computed page-two coordinates. -/
def secondHypercohomologyVerticalEdge (K : DerivedCategory.Plus C) (q : ℤ) :
    (DerivedCategory.Plus.homologyFunctor D q).obj (F.rightDerivedFunctorPlus.obj K) ⟶
      ((secondHypercohomologySpectralSequence F K).page 2).X (0, q) :=
  F.rightDerivedFunctorPlusVerticalEdge q K ≫
    F.rightDerivedZeroIsoSelf.inv.app ((DerivedCategory.Plus.homologyFunctor C q).obj K) ≫
      (secondHypercohomologyPageTwoIso F K 0 q).inv

/-- The full connective horizontal truncation map uses the same page-two reader. -/
def secondHypercohomologyHorizontalEdge (K : DerivedCategory.Plus C) [K.IsGE 0] (p : ℕ) :
    ((secondHypercohomologySpectralSequence F K).page 2).X ((p : ℤ), 0) ⟶
      (DerivedCategory.Plus.homologyFunctor D (p : ℤ)).obj (F.rightDerivedFunctorPlus.obj K) :=
  (secondHypercohomologyPageTwoIso F K p 0).hom ≫ F.rightDerivedFunctorPlusHorizontalEdge p K

/-- The negative derived-index part is zero on every page, rather than assigned
a negative-index ordinary derived functor. -/
theorem secondHypercohomologyPage_isZero_of_negative
    (K : DerivedCategory.Plus C) (r : ℤ) (hr : 2 ≤ r) (p q : ℤ) (hp : p < 0) :
    IsZero (((secondHypercohomologySpectralSequence F K).page r hr).X (p, q)) := by
  apply (secondHypercohomologySpectralObject F K).
    isZero_spectralSequence_page_X_of_isZero_H' Abelian.SpectralObject.coreE₂Cohomological
      r hr (p, q)
  let t := DerivedCategory.Plus.TStructure.t (C := C)
  let W := (t.truncGELT q (q + 1)).obj K
  haveI : W.IsGE q := by dsimp [W]; infer_instance
  haveI := F.rightDerivedFunctorPlus_obj_isGE W q
  change IsZero ((DerivedCategory.Plus.homologyFunctor D (p + q)).obj
    (F.rightDerivedFunctorPlus.obj W))
  exact DerivedCategory.Plus.isZero_homology_of_isGE _ q (p + q) (by omega)

/-- The input's lower cohomological support is retained on every page. -/
theorem secondHypercohomologyPage_isZero_below_bound
    (K : DerivedCategory.Plus C) (a : ℤ) [K.IsGE a]
    (r : ℤ) (hr : 2 ≤ r) (p q : ℤ) (hq : q < a) :
    IsZero (((secondHypercohomologySpectralSequence F K).page r hr).X (p, q)) := by
  apply (secondHypercohomologySpectralObject F K).
    isZero_spectralSequence_page_X_of_isZero_H' Abelian.SpectralObject.coreE₂Cohomological
      r hr (p, q)
  let t := DerivedCategory.Plus.TStructure.t (C := C)
  let H := F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor D 0
  haveI : K.IsGE (q + 1) := t.isGE_of_ge K (q + 1) a (by omega)
  have hLT : IsZero ((t.truncLT (q + 1)).obj K) :=
    t.isZero_truncLT_obj_of_isGE (q + 1) K
  change IsZero ((H.shift (p + q)).obj ((t.truncGELT q (q + 1)).obj K))
  exact (H.shift (p + q)).map_isZero ((t.truncGE q).map_isZero hLT)

/-- The first nonzero differential has bidegree `(2,-1)` and is the connecting
map of the original adjacent Postnikov intervals. -/
theorem secondHypercohomology_first_differential
    (K : DerivedCategory.Plus C) (p q : ℤ) :
    ((secondHypercohomologySpectralSequence F K).page 2).d (p, q) (p + 2, q - 1) =
      ((secondHypercohomologySpectralObject F K).spectralSequenceFirstPageXIso
        Abelian.SpectralObject.coreE₂Cohomological (p, q)
        (q : EInt) ((q + 1 : ℤ) : EInt) rfl rfl (p + q) rfl).hom ≫
      (secondHypercohomologySpectralObject F K).δ
        (homOfLE (show ((q - 1 : ℤ) : EInt) ≤ (q : EInt) by simp))
        (homOfLE (show (q : EInt) ≤ ((q + 1 : ℤ) : EInt) by simp))
        (p + q) (p + q + 1) rfl ≫
      ((secondHypercohomologySpectralObject F K).spectralSequenceFirstPageXIso
        Abelian.SpectralObject.coreE₂Cohomological (p + 2, q - 1)
        ((q - 1 : ℤ) : EInt) (q : EInt) rfl
        (by change (q : EInt) = ((q - 1 + 1 : ℤ) : EInt); rw [sub_add_cancel])
        (p + q + 1) (by dsimp; omega)).inv := by
  exact (secondHypercohomologySpectralObject F K).spectralSequence_first_page_d_eq
    Abelian.SpectralObject.coreE₂Cohomological (p, q) (p + 2, q - 1) rfl
    ((q - 1 : ℤ) : EInt) (q : EInt) ((q + 1 : ℤ) : EInt)
    rfl rfl rfl (p + q) (p + q + 1) rfl rfl

end CategoryTheory.Functor
