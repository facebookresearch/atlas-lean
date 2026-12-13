/-
Copyright (c) Meta Platforms, Inc. and affiliates.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Algebra.Homology.CartanEilenberg.IntModelCategory
public import MathlibExt.Algebra.Homology.CartanEilenberg.IntSecondFamilyDerivedComplexNaturality

/-!
# Full-page and all-degree functors of supplied CE totals

A structural domain supplies the actual mapped total for each chosen model.
The native total and full spectral-sequence maps of its genuine augmentation
squares form functors. Native homology then gives the all-integer total-H
functor, and the established standard second-page comparison is a natural
isomorphism with the ordinary derived-cohomology functor.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂
open HomologicalComplex₂.ResolutionProductTailComplexMorphism

universe uC vC uD vD

namespace CochainComplex.SpecifiedCE

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]

/-- The structural domain records only existence of the actual coefficient total. -/
def totalModels (F : C ⥤ D) [F.Additive] : ObjectProperty (Models C) :=
  fun X => (F.op.mapBicomplexInt X.resolution.bicomplex).HasTotal (.down ℤ)

/-- The two-coefficient domain retains exactly both actual mapped-total hypotheses. -/
def commonTotalModels (F G : C ⥤ D) [F.Additive] [G.Additive] : ObjectProperty (Models C) :=
  fun X => totalModels F X ∧ totalModels G X

/-- A model in the structural domain has its original supplied coefficient total. -/
instance totalModels_hasTotal (F : C ⥤ D) [F.Additive] (X : (totalModels F).FullSubcategory) :
    (F.op.mapBicomplexInt X.obj.resolution.bicomplex).HasTotal (.down ℤ) := X.property

/-- The common domain retains the original first coefficient total. -/
instance commonTotalModels_hasTotal_left (F G : C ⥤ D) [F.Additive] [G.Additive]
    (X : (commonTotalModels F G).FullSubcategory) :
    (F.op.mapBicomplexInt X.obj.resolution.bicomplex).HasTotal (.down ℤ) := X.property.1

/-- The common domain retains the original second coefficient total. -/
instance commonTotalModels_hasTotal_right (F G : C ⥤ D) [F.Additive] [G.Additive]
    (X : (commonTotalModels F G).FullSubcategory) :
    (G.op.mapBicomplexInt X.obj.resolution.bicomplex).HasTotal (.down ℤ) := X.property.2

variable (P : ObjectProperty (Models C)) (F : C ⥤ D) [F.Additive]
  [hF : ∀ X : P.FullSubcategory,
    (F.op.mapBicomplexInt X.obj.resolution.bicomplex).HasTotal (.down ℤ)]

/-- The functor retains the actual specified product total and native map of each given CE lift. -/
def totalFunctor : P.FullSubcategory ⥤ CochainComplex D ℤ where
  obj X := (F.op.mapBicomplexInt X.obj.resolution.bicomplex).dualResolutionTotal
  map f := oppositeTotalMap (F.op.mapBicomplexIntFunctor.map (lift f.hom))
  map_id X := by
    simp only [ObjectProperty.FullSubcategory.id_hom, lift_id, Functor.map_id, oppositeTotalMap_id]
  map_comp f g := by
    simp only [ObjectProperty.FullSubcategory.comp_hom, lift_comp,
      Functor.map_comp, oppositeTotalMap_comp]

/-- The same given CE lifts act on the entire genuine native spectral sequence. -/
def fullSpectralSequenceFunctor : P.FullSubcategory ⥤ CategoryTheory.SpectralSequence D
    (fun r => ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)) 1 where
  obj X := (F.op.mapBicomplexInt X.obj.resolution.bicomplex).dualResolutionTailSpectralSequence
  map f := spectralSequenceHom (F.op.mapBicomplexIntFunctor.map (lift f.hom))
  map_id X := by
    simp only [ObjectProperty.FullSubcategory.id_hom, lift_id, Functor.map_id,
      spectralSequenceHom_id]
  map_comp f g := by
    simp only [ObjectProperty.FullSubcategory.comp_hom, lift_comp,
      Functor.map_comp, spectralSequenceHom_comp]

/-- Every integer total-cohomology degree is functorial on the actual given CE squares. -/
def hypercohomologyDegreeFunctor (n : ℤ) : P.FullSubcategory ⥤ D :=
  totalFunctor P F ⋙ HomologicalComplex.homologyFunctor D (.up ℤ) n

/-- Evaluation gives a functor at every actual native page and bidegree. -/
def pageTermFunctor (r : ℤ) (hr : 1 ≤ r) (pq : ℤ × ℤ) : P.FullSubcategory ⥤ D :=
  fullSpectralSequenceFunctor P F ⋙ CategoryTheory.SpectralSequence.pageFunctor D
    (fun s => ComplexShape.up' ((s, 1 - s) : ℤ × ℤ)) 1 r hr ⋙
      HomologicalComplex.eval D (ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)) pq

variable [HasInjectiveResolutions C]

/-- The standard ordinary coefficient object uses the actual input complex and its homology map. -/
def ordinaryDegreeFunctor (p : ℕ) (q : ℤ) : P.FullSubcategory ⥤ D :=
  P.ι ⋙ complexFunctor C ⋙ HomologicalComplex.homologyFunctor C (.up ℤ) q ⋙ F.rightDerived p

/-- The existing actual second-page chart is a genuine natural isomorphism of model functors. -/
def secondPageNatIso (p : ℕ) (q : ℤ) : pageTermFunctor P F 2 (by omega) ((p : ℤ), q) ≅
    ordinaryDegreeFunctor P F p q :=
  NatIso.ofComponents (fun X => X.obj.resolution.secondFamilyPageTwoDerivedIso F p q)
    (fun {X Y} f =>
      CochainComplex.InjectiveCartanEilenbergResolutionInt.secondFamilyPageTwoDerivedIso_complexMap
        X.obj.resolution Y.obj.resolution ((complexFunctor C).map f.hom)
        (lift f.hom) (lift_augmentation f.hom) F p q)

/-- The natural isomorphism retains the actual original ordinary computing map at every object. -/
@[simp]
theorem secondPageNatIso_hom_app (p : ℕ) (q : ℤ) (X : P.FullSubcategory) :
    (secondPageNatIso P F p q).hom.app X =
      (X.obj.resolution.secondFamilyPageTwoDerivedIso F p q).hom := rfl

end CochainComplex.SpecifiedCE
