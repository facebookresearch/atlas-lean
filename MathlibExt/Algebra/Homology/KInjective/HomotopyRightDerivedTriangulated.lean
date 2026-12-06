/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/

module

public import MathlibExt.Algebra.Homology.KInjective.HomotopyDerivability
public import Mathlib.CategoryTheory.Functor.Derived.RightDerivedCommShift
public import Mathlib.CategoryTheory.Localization.DerivabilityStructure.DerivesTriangulated

/-!
# Triangulated right-derived functors through K-injective models

The actual full K-injective homotopy subcategory is triangulated. Its right
derivability structure constructs pointwise right-derived functors. The native
total right-derived functor, with its real universal unit and induced shift
compatibility, is triangulated whenever the original homotopy functor is.
The same result holds for any genuinely universal right-derived functor and
shift-compatible universal unit.
-/

@[expose] public section

noncomputable section

universe wD w vH uH v u

open CategoryTheory CategoryTheory.Limits

namespace HomotopyCategory.KInjectiveResolution

variable (C : Type u) [Category.{v} C] [Abelian C]
  [IsGrothendieckAbelian.{w} C] [HasDerivedCategory.{wD} C]

/-- Every arrow in the derived category is the image, up to an actual arrow
isomorphism, of an arrow between K-injective homotopy models. -/
instance qh_mapArrow_essSurj :
    (show HomotopyCategory C (ComplexShape.up ℤ) ⥤ DerivedCategory C from
      DerivedCategory.Qh).mapArrow.EssSurj where
  mem_essImage φ := by
    let I := (toDerived C).objPreimage φ.left
    let J := (toDerived C).objPreimage φ.right
    let eI := (toDerived C).objObjPreimageIso φ.left
    let eJ := (toDerived C).objObjPreimageIso φ.right
    let g : I ⟶ J := (toDerived C).preimage (eI.hom ≫ φ.hom ≫ eJ.inv)
    refine ⟨Arrow.mk ((inclusion C).map g), ⟨Arrow.isoMk eI eJ ?_⟩⟩
    symm
    change (toDerived C).map g ≫ eJ.hom = eI.hom ≫ φ.hom
    have hg : (toDerived C).map g = eI.hom ≫ φ.hom ≫ eJ.inv :=
      (toDerived C).map_preimage (eI.hom ≫ φ.hom ≫ eJ.inv)
    simpa only [Category.assoc, eJ.inv_hom_id, Category.comp_id] using
      congrArg (fun f => f ≫ eJ.hom) hg

variable {H : Type uH} [Category.{vH} H]

/-- The canonical native total right-derived functor, whose existence is earned
from the K-injective homotopy derivability structure. -/
def totalRightDerived (F : HomotopyCategory C (ComplexShape.up ℤ) ⥤ H) :
    DerivedCategory C ⥤ H :=
  letI : F.HasPointwiseRightDerivedFunctor (weakEquivalences C) :=
    hasPointwiseRightDerivedFunctor C F
  F.totalRightDerived
    (show HomotopyCategory C (ComplexShape.up ℤ) ⥤ DerivedCategory C from
      DerivedCategory.Qh) (weakEquivalences C)

/-- The real universal unit of the canonical total right-derived functor. -/
def totalRightDerivedUnit (F : HomotopyCategory C (ComplexShape.up ℤ) ⥤ H) :
    F ⟶ (show HomotopyCategory C (ComplexShape.up ℤ) ⥤ DerivedCategory C from
      DerivedCategory.Qh) ⋙ totalRightDerived C F :=
  letI : F.HasPointwiseRightDerivedFunctor (weakEquivalences C) :=
    hasPointwiseRightDerivedFunctor C F
  F.totalRightDerivedUnit
    (show HomotopyCategory C (ComplexShape.up ℤ) ⥤ DerivedCategory C from
      DerivedCategory.Qh) (weakEquivalences C)

instance totalRightDerived_isRightDerivedFunctor
    (F : HomotopyCategory C (ComplexShape.up ℤ) ⥤ H) :
    (totalRightDerived C F).IsRightDerivedFunctor
      (totalRightDerivedUnit C F) (weakEquivalences C) := by
  letI : F.HasPointwiseRightDerivedFunctor (weakEquivalences C) :=
    hasPointwiseRightDerivedFunctor C F
  change (F.totalRightDerived
    (show HomotopyCategory C (ComplexShape.up ℤ) ⥤ DerivedCategory C from
      DerivedCategory.Qh) (weakEquivalences C)).IsRightDerivedFunctor
        (F.totalRightDerivedUnit
          (show HomotopyCategory C (ComplexShape.up ℤ) ⥤ DerivedCategory C from
            DerivedCategory.Qh) (weakEquivalences C)) (weakEquivalences C)
  infer_instance

section Shift

variable [HasShift H ℤ]
  (F : HomotopyCategory C (ComplexShape.up ℤ) ⥤ H) [F.CommShift ℤ]

/-- The shift structure is the native structure induced by the actual universal unit. -/
instance totalRightDerived_commShift : (totalRightDerived C F).CommShift ℤ :=
  Functor.IsRightDerivedFunctor.commShift (totalRightDerived C F)
    (totalRightDerivedUnit C F) (weakEquivalences C) ℤ

/-- The actual universal unit commutes with the induced shifts. -/
instance totalRightDerivedUnit_commShift :
    NatTrans.CommShift (totalRightDerivedUnit C F) ℤ :=
  Functor.IsRightDerivedFunctor.natTrans_commShift (totalRightDerived C F)
    (totalRightDerivedUnit C F) (weakEquivalences C) ℤ

end Shift

section Triangulated

variable [HasZeroObject H] [HasShift H ℤ] [Preadditive H]
  [∀ (n : ℤ), (shiftFunctor H n).Additive] [Pretriangulated H]
  (F : HomotopyCategory C (ComplexShape.up ℤ) ⥤ H)
  [F.CommShift ℤ] [F.IsTriangulated]

/-- Any genuinely universal right-derived functor of a triangulated homotopy
functor is triangulated when its universal unit is shift-compatible. -/
theorem isTriangulated_of_isRightDerivedFunctor
    {RF : DerivedCategory C ⥤ H} [RF.CommShift ℤ]
    (α : F ⟶ (show HomotopyCategory C (ComplexShape.up ℤ) ⥤ DerivedCategory C from
      DerivedCategory.Qh) ⋙ RF) [NatTrans.CommShift α ℤ]
    [RF.IsRightDerivedFunctor α (weakEquivalences C)] : RF.IsTriangulated := by
  letI : (localizer C).functor.CommShift ℤ :=
    inferInstanceAs ((property C).ι.CommShift ℤ)
  letI : (localizer C).functor.IsTriangulated :=
    inferInstanceAs ((property C).ι.IsTriangulated)
  exact (derives C F).isTriangulated_of_isRightDerivedFunctor α

/-- The canonical total right-derived functor is triangulated, using the actual
derived unit and its native induced shift structure. -/
theorem totalRightDerived_isTriangulated : (totalRightDerived C F).IsTriangulated :=
  isTriangulated_of_isRightDerivedFunctor C F (totalRightDerivedUnit C F)

/-- The complete K-injective homotopy derivation certificate combines the actual
resolution units, arrow resolutions, right derivability, localization equivalence,
and the canonical triangulated total right-derived functor with its genuine unit. -/
theorem homotopy_derivation_certificate :
    (property C).IsTriangulated ∧
    (localizer C).HasRightResolutions ∧
    (∀ X, weakEquivalences C ((unit C).app X)) ∧
    (localizer C).arrow.HasRightResolutions ∧
    (localizer C).IsRightDerivabilityStructure ∧
    (toDerived C).IsEquivalence ∧
    (localizer C).Derives F ∧
    Nonempty ((totalRightDerived C F).CommShift ℤ) ∧
    NatTrans.CommShift (totalRightDerivedUnit C F) ℤ ∧
    (totalRightDerived C F).IsRightDerivedFunctor
      (totalRightDerivedUnit C F) (weakEquivalences C) ∧
    (totalRightDerived C F).IsTriangulated :=
  ⟨inferInstance, objectResolution_nonempty C, unit_mem C,
    hasRightResolutions_arrow C, isRightDerivabilityStructure C,
    inferInstance, derives C F, ⟨inferInstance⟩, inferInstance,
    inferInstance, totalRightDerived_isTriangulated C F⟩

end Triangulated

end HomotopyCategory.KInjectiveResolution
