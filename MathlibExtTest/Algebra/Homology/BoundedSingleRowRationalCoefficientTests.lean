/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExtTest.Algebra.Homology.BoundedSingleRowRationalDualUnitTests
public import MathlibExt.Algebra.Homology.DerivedCategory.BoundedSingleRowCoefficientUnit
import Mathlib.Tactic

/-!
# Rational scalar-two coefficients in the actual original model unit

Retain the actual finite two-cell opposite rational complex and the ordinary
Hom coefficient functor from the preceding client. Multiplication by two gives
an actual nonzero, nonidentity coefficient natural transformation. The original
single-row augmentation and its computed native derived unit satisfy the
coefficient square. Because that native unit is already proved invertible, the
actual native right-derived coefficient is its exact conjugate.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

namespace BoundedSingleRowRationalDual

/-- **Actual scalar-two coefficient transformation.** Use twice the identity
natural transformation of the ordinary additive Hom functor. No coefficient
isomorphism is assumed.

Source: derived here. -/
def scalarTwo : F ⟶ F := 2 • 𝟙 F

/-- **Pointwise scalar-two action.** At every opposite rational module, the
actual coefficient is multiplication by two on its ordinary Hom group.

Source: derived here. -/
lemma scalarTwo_app (Y : C) : scalarTwo.app Y = 2 • 𝟙 (F.obj Y) := rfl

/-- **The actual rational-line coefficient.** At the opposite rational line,
the pointwise transformation is the ordinary Hom-functor image of the concrete
nonidentity multiplication-two source map.

Source: derived here. -/
lemma scalarTwo_app_X : scalarTwo.app X = F.map two := by
  apply AddCommGrpCat.ext
  intro f
  change 2 • f = (2 • (𝟙 V)) ≫ f
  simp only [nsmul_comp, Category.id_comp]

/-- **Nonzero coefficient transformation.** Evaluation at the actual opposite
rational line reduces to the previously proved nonzero Hom coefficient.

Source: derived here. -/
lemma scalarTwo_ne_zero : scalarTwo ≠ 0 := by
  intro h
  have hX := congrArg (fun η : F ⟶ F => η.app X) h
  rw [scalarTwo_app_X] at hX
  exact F_two_ne_zero hX

/-- **Nonidentity coefficient transformation.** The actual rational-line
component is nonidentity, so the whole coefficient transformation is nonidentity.

Source: derived here. -/
lemma scalarTwo_ne_id : scalarTwo ≠ 𝟙 F := by
  intro h
  have hX := congrArg (fun η : F ⟶ F => η.app X) h
  rw [scalarTwo_app_X] at hX
  exact F_two_ne_id hX

universe wC wD
variable [HasDerivedCategory.{wC} C] [HasDerivedCategory.{wD} AddCommGrpCat]

local notation "L" => HomologicalComplex₂.boundedOriginalProductTotalInputPlus 0 A A_below
local notation "J" => HomologicalComplex₂.originalSingleRowTotalPlus A 0 A_below
local notation "QC" => (DerivedCategory.Plus.Q : CochainComplex.Plus C ⥤ DerivedCategory.Plus C)
local notation "QD" => (DerivedCategory.Plus.Q : CochainComplex.Plus AddCommGrpCat ⥤
  DerivedCategory.Plus AddCommGrpCat)
local notation "u" => F.rightDerivedFunctorPlusUnit.app L

/-- **Actual rational original-model coefficient square.** The concrete
scalar-two coefficient on the original single-row total commutes with the
computed native right-derived coefficient and both actual original model maps.

Source: derived here. -/
lemma rational_original_model_coefficient :
    QD.map (scalarTwo.mapCochainComplexPlus.app J) ≫ modelIso.hom =
      modelIso.hom ≫ scalarTwo.rightDerivedFunctorPlus.app (QC.obj L) :=
  HomologicalComplex₂.originalSingleRowRightDerivedPlusIso_coefficient
    A 0 A_below A_unop_injective F F scalarTwo

/-- **Actual rational original-unit coefficient square.** The scalar-two map
on the ordinary coefficient complex commutes with the same native unit on the
actual original bounded cochain input.

Source: derived here. -/
lemma rational_native_unit_coefficient :
    u ≫ scalarTwo.rightDerivedFunctorPlus.app (QC.obj L) =
      QD.map (scalarTwo.mapCochainComplexPlus.app L) ≫ u :=
  HomologicalComplex₂.originalSingleRowNativeUnit_coefficient
    A 0 A_below A_unop_injective F F scalarTwo

/-- **Native right-derived coefficient determined by the actual unit.** The
already computed invertible unit identifies the native scalar-two coefficient
with the exact conjugate of the ordinary coefficient map. This is a conclusion
of the actual finite model, rather than an assumed coefficient outcome.

Source: derived here. -/
lemma rational_native_coefficient_conjugate :
    scalarTwo.rightDerivedFunctorPlus.app (QC.obj L) =
      (asIso u).inv ≫ QD.map (scalarTwo.mapCochainComplexPlus.app L) ≫ (asIso u).hom := by
  apply (cancel_epi (asIso u).hom).1
  simp only [← Category.assoc, Iso.hom_inv_id_assoc]
  exact rational_native_unit_coefficient

/-- **Ordinary homology of the actual unit remains invertible.** In each
integer degree, the native ordinary-homology functor carries the computed unit
isomorphism to an isomorphism on the actual right-derived homology target.

Source: derived here. -/
instance rational_native_unit_homology_isIso (n : ℤ) :
    IsIso ((DerivedCategory.Plus.homologyFunctor AddCommGrpCat n).map u) := by
  infer_instance

/-- **Ordinary homology retains the actual coefficient square.** Applying the
native ordinary-homology functor to the earned scalar-two unit square gives the
same coefficient relation in every integer degree.

Source: derived here. -/
lemma rational_native_unit_homology_coefficient (n : ℤ) :
    (DerivedCategory.Plus.homologyFunctor AddCommGrpCat n).map u ≫
      (DerivedCategory.Plus.homologyFunctor AddCommGrpCat n).map
        (scalarTwo.rightDerivedFunctorPlus.app (QC.obj L)) =
      (DerivedCategory.Plus.homologyFunctor AddCommGrpCat n).map
          (QD.map (scalarTwo.mapCochainComplexPlus.app L)) ≫
        (DerivedCategory.Plus.homologyFunctor AddCommGrpCat n).map u := by
  have h := congrArg ((DerivedCategory.Plus.homologyFunctor AddCommGrpCat n).map)
    rational_native_unit_coefficient
  simpa only [Functor.map_comp] using h

end BoundedSingleRowRationalDual
