/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.SequentialHomotopyLimit
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialFunctorComparison

/-!
# Coefficient transport of the actual tower homotopy limit

The existing product comparison square for D_A gives a native cone map.
Together with the additive cone isomorphism and the native shift
comparison, it maps Φ(holim A) to holim(ΦA). Only preservation of the
particular tower product is used for an isomorphism conclusion.

SequentialFunctorComparison is a shared tracked source interface; its
Atlas-public qualification is recorded separately in the source packet.
No right-derived-limit comparison is assumed or duplicated here.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe uC vC uD vD

namespace CochainComplex

variable {C : Type uC} [Category.{vC} C] [Preadditive C] [HasBinaryBiproducts C]
  {D : Type uD} [Category.{vD} D] [Preadditive D] [HasBinaryBiproducts D]
  [HasCountableProducts (CochainComplex C ℤ)] [HasCountableProducts (CochainComplex D ℤ)]
  (Φ : C ⥤ D) [Φ.Additive] (A : ℕᵒᵖ ⥤ CochainComplex C ℤ)

private theorem upInt_has_predecessor : ∀ j : ℤ, ∃ i, (ComplexShape.up ℤ).Rel i j :=
  fun j => ⟨j - 1, by change j - 1 + 1 = j; omega⟩

/-- The actual product-comparison square as a morphism of cone arrows. -/
def sequentialCoefficientDifferenceArrow :
    Arrow.mk ((Φ.mapHomologicalComplex (ComplexShape.up ℤ)).map (sequentialDifference A)) ⟶
      Arrow.mk (sequentialDifference (A ⋙ Φ.mapHomologicalComplex (ComplexShape.up ℤ))) :=
  Arrow.homMk
    (piComparison (Φ.mapHomologicalComplex (ComplexShape.up ℤ)) (fun n => A.obj (Opposite.op n)))
    (piComparison (Φ.mapHomologicalComplex (ComplexShape.up ℤ)) (fun n => A.obj (Opposite.op n)))
    (sequentialDifference_piComparison (Φ.mapHomologicalComplex (ComplexShape.up ℤ)) A).symm

/-- Additive coefficients and the actual product square give the unshifted cone comparison. -/
def sequentialHomotopyLimitConeCoefficientMap :
    (Φ.mapHomologicalComplex (ComplexShape.up ℤ)).obj (sequentialHomotopyLimitCone A) ⟶
      sequentialHomotopyLimitCone (A ⋙ Φ.mapHomologicalComplex (ComplexShape.up ℤ)) :=
  (mappingCone.mapHomologicalComplexIso (sequentialDifference A) Φ).hom ≫
    homotopyCofiber.mapArrowHom
      ((Φ.mapHomologicalComplex (ComplexShape.up ℤ)).map (sequentialDifference A))
      (sequentialDifference (A ⋙ Φ.mapHomologicalComplex (ComplexShape.up ℤ)))
      upInt_has_predecessor (sequentialCoefficientDifferenceArrow Φ A)

/-- The comparison uses the actual coefficient image of cone(D)[-1]. -/
def sequentialHomotopyLimitCoefficientMap :
    (Φ.mapHomologicalComplex (ComplexShape.up ℤ)).obj (sequentialHomotopyLimit A) ⟶
      sequentialHomotopyLimit (A ⋙ Φ.mapHomologicalComplex (ComplexShape.up ℤ)) :=
  ((Φ.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso (-1)).hom.app
      (sequentialHomotopyLimitCone A) ≫
    (CochainComplex.shiftFunctor D (-1)).map (sequentialHomotopyLimitConeCoefficientMap Φ A)

variable [PreservesLimit (Discrete.functor (fun n => A.obj (Opposite.op n)))
  (Φ.mapHomologicalComplex (ComplexShape.up ℤ))]

/-- Preservation of the actual tower product earns the arrow comparison isomorphism. -/
def sequentialCoefficientDifferenceArrowIso :
    Arrow.mk ((Φ.mapHomologicalComplex (ComplexShape.up ℤ)).map (sequentialDifference A)) ≅
      Arrow.mk (sequentialDifference (A ⋙ Φ.mapHomologicalComplex (ComplexShape.up ℤ))) :=
  Arrow.isoMk
    (PreservesProduct.iso (Φ.mapHomologicalComplex (ComplexShape.up ℤ))
      (fun n => A.obj (Opposite.op n)))
    (PreservesProduct.iso (Φ.mapHomologicalComplex (ComplexShape.up ℤ))
      (fun n => A.obj (Opposite.op n))) (by
      simpa only [PreservesProduct.iso_hom] using
        (sequentialDifference_piComparison (Φ.mapHomologicalComplex (ComplexShape.up ℤ)) A).symm)

/-- The earned arrow isomorphism retains the original product-comparison square. -/
@[simp]
theorem sequentialCoefficientDifferenceArrowIso_hom :
    (sequentialCoefficientDifferenceArrowIso Φ A).hom = sequentialCoefficientDifferenceArrow Φ A := by
  apply Arrow.hom_ext <;> simp only [sequentialCoefficientDifferenceArrowIso,
    sequentialCoefficientDifferenceArrow, Arrow.isoMk_hom_left, Arrow.isoMk_hom_right,
    Arrow.homMk_left, Arrow.homMk_right, PreservesProduct.iso_hom]

/-- The actual product preservation, additive cone and shift comparisons earn the holim iso. -/
def sequentialHomotopyLimitCoefficientIso :
    (Φ.mapHomologicalComplex (ComplexShape.up ℤ)).obj (sequentialHomotopyLimit A) ≅
      sequentialHomotopyLimit (A ⋙ Φ.mapHomologicalComplex (ComplexShape.up ℤ)) :=
  ((Φ.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso (-1)).app
      (sequentialHomotopyLimitCone A) ≪≫
    (CochainComplex.shiftFunctor D (-1)).mapIso
      (mappingCone.mapHomologicalComplexIso (sequentialDifference A) Φ ≪≫
        homotopyCofiber.mapArrowIso
          ((Φ.mapHomologicalComplex (ComplexShape.up ℤ)).map (sequentialDifference A))
          (sequentialDifference (A ⋙ Φ.mapHomologicalComplex (ComplexShape.up ℤ)))
          upInt_has_predecessor (sequentialCoefficientDifferenceArrowIso Φ A))

/-- The earned coefficient isomorphism has the previously constructed actual map as its hom. -/
@[simp]
theorem sequentialHomotopyLimitCoefficientIso_hom :
    (sequentialHomotopyLimitCoefficientIso Φ A).hom = sequentialHomotopyLimitCoefficientMap Φ A := by
  dsimp only [sequentialHomotopyLimitCoefficientIso, sequentialHomotopyLimitCoefficientMap,
    sequentialHomotopyLimitConeCoefficientMap, homotopyCofiber.mapArrowIso]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Functor.map_comp,
    sequentialCoefficientDifferenceArrowIso_hom]

/-- The particular product preservation earns the isomorphism of the actual holim map. -/
instance isIso_sequentialHomotopyLimitCoefficientMap :
    IsIso (sequentialHomotopyLimitCoefficientMap Φ A) := by
  rw [← sequentialHomotopyLimitCoefficientIso_hom]
  exact Iso.isIso_hom _

end CochainComplex
