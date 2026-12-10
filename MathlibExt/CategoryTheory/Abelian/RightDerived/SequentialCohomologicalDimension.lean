/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.SequentialLimit

/-!
# Higher right-derived sequential limits vanish

The same actual injective-resolution tower computes all higher degrees.
Every positive coefficient homology object is zero. The canonical Milnor
sequence therefore has zero endpoints from degree two onward.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

namespace CategoryTheory.InverseTower

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]
  [HasCountableProducts C] [CountableAB4Star C] [HasLimitsOfShape ℕᵒᵖ C]
  [HasInjectiveResolutions (ℕᵒᵖ ⥤ C)]

theorem resolutionPositiveHomologyTower_isZero {A : ℕᵒᵖ ⥤ C}
    (I : InjectiveResolution A) (p : ℕ) :
    IsZero (sequentialHomologyTower (resolutionTower I) (p + 1)) :=
  Functor.isZero _ (fun n => resolutionPositiveHomology_isZero I n p)

theorem resolutionPositiveHomologyProduct_isZero {A : ℕᵒᵖ ⥤ C}
    (I : InjectiveResolution A) (p : ℕ) :
    IsZero (sequentialProduct (sequentialHomologyTower (resolutionTower I) (p + 1))) := by
  apply (limit.isLimit _).isZero_pt
  apply Functor.isZero
  intro n
  exact resolutionPositiveHomology_isZero I (op n.as) p

theorem resolutionPositiveHomologyLimOne_isZero {A : ℕᵒᵖ ⥤ C}
    (I : InjectiveResolution A) (p : ℕ) :
    IsZero (sequentialLimOne (sequentialHomologyTower (resolutionTower I) (p + 1))) :=
  IsZero.of_epi_eq_zero (sequentialLimOneπ _)
    ((resolutionPositiveHomologyProduct_isZero I p).eq_zero_of_src _)

theorem resolutionPositiveHomologyLimit_isZero {A : ℕᵒᵖ ⥤ C}
    (I : InjectiveResolution A) (p : ℕ) :
    IsZero (limit (sequentialHomologyTower (resolutionTower I) (p + 1))) :=
  (limit.isLimit _).isZero_pt (resolutionPositiveHomologyTower_isZero I p)

theorem resolutionLimit_higherHomology_isZero {A : ℕᵒᵖ ⥤ C}
    (I : InjectiveResolution A) (p : ℕ) :
    IsZero ((limit (resolutionTower I)).homology (p + 2)) :=
  (sequentialMilnorShortComplex_shortExact (resolutionTower I)
    (resolutionDifference_epi I) (p + 1) (p + 2) (by rfl)).exact.isZero_of_both_isZero
      (resolutionPositiveHomologyLimOne_isZero I p)
      (resolutionPositiveHomologyLimit_isZero I (p + 1))

theorem rightDerived_higher_isZero {A : ℕᵒᵖ ⥤ C}
    (I : InjectiveResolution A) (p : ℕ) :
    IsZero (((lim (J := ℕᵒᵖ) (C := C)).rightDerived (p + 2)).obj A) :=
  IsZero.of_iso (resolutionLimit_higherHomology_isZero I p)
    (I.isoRightDerivedObj (lim (J := ℕᵒᵖ) (C := C)) (p + 2) ≪≫
      (homologyFunctor C (ComplexShape.up ℕ) (p + 2)).mapIso (resolutionLimitIso I).symm)

end CategoryTheory.InverseTower

namespace CategoryTheory.Limits

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]
  [HasCountableProducts C] [CountableAB4Star C] [HasLimitsOfShape ℕᵒᵖ C]
  [HasInjectiveResolutions (ℕᵒᵖ ⥤ C)]

theorem sequentialRightDerivedHigher_isZero (A : ℕᵒᵖ ⥤ C) (p : ℕ) :
    IsZero (((lim (J := ℕᵒᵖ) (C := C)).rightDerived (p + 2)).obj A) :=
  InverseTower.rightDerived_higher_isZero (injectiveResolution A) p

theorem sequentialRightDerivedHigher_isZeroFunctor (p : ℕ) :
    IsZero ((lim (J := ℕᵒᵖ) (C := C)).rightDerived (p + 2)) :=
  Functor.isZero _ (fun A => sequentialRightDerivedHigher_isZero A p)

end CategoryTheory.Limits
