/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.DerivedCategory.ProjectiveResolutionMinusSingleModel

/-!
# Naturality of projective singleton computation

The singleton computation comparison commutes with coefficient transformations
and strict maps of projective resolutions. The proofs use its resolution
equation and the left-derived counit squares, retaining the augmentation.
-/

@[expose] public noncomputable section

universe uC vC wC uD vD wD

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ProjectiveResolution

variable {C : Type uC} [Category.{vC} C] [Abelian C] [EnoughProjectives C]
  [HasDerivedCategory.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  {X : C} (P : ProjectiveResolution X) {F G : C ⥤ D} [F.Additive] [G.Additive]

/-- The computed singleton isomorphism commutes with a coefficient transformation. -/
@[reassoc]
theorem minusSingleModelIso_coefficient_naturality (α : F ⟶ G) :
    α.leftDerivedFunctorMinus.app ((DerivedCategory.Minus.Q C).obj (singleMinusInput X)) ≫
        (P.minusSingleModelIso G).hom =
      (P.minusSingleModelIso F).hom ≫ (DerivedCategory.Minus.Q D).map
        (α.mapCochainComplexMinus.app P.cochainMinusModel) := by
  apply (cancel_epi (F.leftDerivedFunctorMinus.map
    ((DerivedCategory.Minus.Q C).map P.minusModelAugmentation))).1
  rw [← Category.assoc, α.leftDerivedFunctorMinus.naturality
    ((DerivedCategory.Minus.Q C).map P.minusModelAugmentation), Category.assoc,
    P.minusSingleModelIso_resolution G, ← Category.assoc, P.minusSingleModelIso_resolution F]
  exact Functor.leftDerivedNatTrans_app F.leftDerivedFunctorMinus G.leftDerivedFunctorMinus
    F.leftDerivedFunctorMinusCounit G.leftDerivedFunctorMinusCounit
    (CochainComplex.Minus.quasiIso C) (DerivedCategory.LeftDerivedMinus.underivedMap α)
    P.cochainMinusModel

/-- The computation comparison commutes with the original strict resolution map. -/
@[reassoc]
theorem minusSingleModelIso_naturality {Y : C} (Q : ProjectiveResolution Y)
    {f : X ⟶ Y} (φ : ProjectiveResolution.Hom P Q f) :
    F.leftDerivedFunctorMinus.map ((DerivedCategory.Minus.Q C).map (singleMinusInputMap f)) ≫
        (Q.minusSingleModelIso F).hom =
      (P.minusSingleModelIso F).hom ≫ (DerivedCategory.Minus.Q D).map
        (F.mapCochainComplexMinus.map (minusModelMap φ)) := by
  apply (cancel_epi (F.leftDerivedFunctorMinus.map
    ((DerivedCategory.Minus.Q C).map P.minusModelAugmentation))).1
  calc
    _ = F.leftDerivedFunctorMinus.map ((DerivedCategory.Minus.Q C).map
        (P.minusModelAugmentation ≫ singleMinusInputMap f)) ≫
          (Q.minusSingleModelIso F).hom := by
      rw [← Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
    _ = F.leftDerivedFunctorMinus.map ((DerivedCategory.Minus.Q C).map
        (minusModelMap φ ≫ Q.minusModelAugmentation)) ≫
          (Q.minusSingleModelIso F).hom := by
      rw [← minusModelAugmentation_naturality φ]
    _ = F.leftDerivedFunctorMinus.map ((DerivedCategory.Minus.Q C).map (minusModelMap φ)) ≫
        F.leftDerivedFunctorMinusCounit.app Q.cochainMinusModel := by
      rw [Functor.map_comp, Functor.map_comp, Category.assoc,
        Q.minusSingleModelIso_resolution F]
    _ = F.leftDerivedFunctorMinusCounit.app P.cochainMinusModel ≫
        (DerivedCategory.Minus.Q D).map (F.mapCochainComplexMinus.map (minusModelMap φ)) :=
      F.leftDerivedFunctorMinusCounit.naturality (minusModelMap φ)
    _ = _ := by rw [← Category.assoc, P.minusSingleModelIso_resolution F]

end CategoryTheory.ProjectiveResolution
