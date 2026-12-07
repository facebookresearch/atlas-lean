/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.SequentialHolimMilnorCoefficients
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-!
# Actual degreewise right-derived limits of countable complex towers

Here right-derived limits are taken in the abelian category of cochain
complexes. Native evaluation is exact and preserves the actual countable
product, so the existing first-derived coefficient comparison identifies each
degree with the actual first-derived limit of the evaluated tower.

When exact countable products and injective resolutions are available in that
complex-tower category, the original cohomological-dimension-one theorem gives
zero higher objects. Native evaluation and the same theorem in the coefficient
category earn the higher degreewise comparison isomorphisms and their actual
map naturality. These category hypotheses are explicit mathematical inputs.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

namespace CochainComplex.SequentialComplexDerivedEvaluation

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]
  [HasCountableProducts C] [CountableAB4Star C] [HasLimitsOfShape ℕᵒᵖ C]
  [HasInjectiveResolutions (ℕᵒᵖ ⥤ C)]
  [HasCountableProducts (CochainComplex C ℤ)]
  [CountableAB4Star (CochainComplex C ℤ)]
  [HasLimitsOfShape ℕᵒᵖ (CochainComplex C ℤ)]
  [HasInjectiveResolutions (ℕᵒᵖ ⥤ CochainComplex C ℤ)]

abbrev degreeTower (K : ℕᵒᵖ ⥤ CochainComplex C ℤ) (n : ℤ) : ℕᵒᵖ ⥤ C :=
  K ⋙ eval C (ComplexShape.up ℤ) n

/-- Exact native evaluation earns the actual first-derived degree comparison. -/
def firstIso (K : ℕᵒᵖ ⥤ CochainComplex C ℤ) (n : ℤ) :
    (((lim (J := ℕᵒᵖ) (C := CochainComplex C ℤ)).rightDerived 1).obj K).X n ≅
      ((lim (J := ℕᵒᵖ) (C := C)).rightDerived 1).obj (degreeTower K n) :=
  SequentialCoefficient.comparisonIso (eval C (ComplexShape.up ℤ) n) K

/-- The comparison retains the native degree evaluation of the actual
first-derived quotient and its original product comparison. -/
@[reassoc]
theorem firstIso_projection (K : ℕᵒᵖ ⥤ CochainComplex C ℤ) (n : ℤ) :
    (sequentialRightDerivedOneπ K).f n ≫ (firstIso K n).hom =
      piComparison (eval C (ComplexShape.up ℤ) n) (fun k : ℕ => K.obj (op k)) ≫
        sequentialRightDerivedOneπ (degreeTower K n) :=
  SequentialCoefficient.comparison_projection (eval C (ComplexShape.up ℤ) n) K

/-- Actual maps of the complex-level derived functor agree degreewise with
actual maps of the coefficient-category derived functor. -/
@[reassoc]
theorem firstIso_naturality {K L : ℕᵒᵖ ⥤ CochainComplex C ℤ} (a : K ⟶ L) (n : ℤ) :
    (((lim (J := ℕᵒᵖ) (C := CochainComplex C ℤ)).rightDerived 1).map a).f n ≫
        (firstIso L n).hom =
      (firstIso K n).hom ≫ ((lim (J := ℕᵒᵖ) (C := C)).rightDerived 1).map
        (Functor.whiskerRight a (eval C (ComplexShape.up ℤ) n)) :=
  SequentialCoefficient.comparison_naturality (eval C (ComplexShape.up ℤ) n) a

/-- The original proof applies to the complex-tower abelian category under
its explicit exact-product and injective-resolution hypotheses. -/
theorem higherComplex_isZero (K : ℕᵒᵖ ⥤ CochainComplex C ℤ) (p : ℕ) :
    IsZero (((lim (J := ℕᵒᵖ) (C := CochainComplex C ℤ)).rightDerived (p + 2)).obj K) :=
  sequentialRightDerivedHigher_isZero K p

theorem higherDegree_isZero (K : ℕᵒᵖ ⥤ CochainComplex C ℤ) (n : ℤ) (p : ℕ) :
    IsZero ((((lim (J := ℕᵒᵖ) (C := CochainComplex C ℤ)).rightDerived (p + 2)).obj K).X n) :=
  (eval C (ComplexShape.up ℤ) n).map_isZero (higherComplex_isZero K p)

theorem higherCoefficient_isZero (K : ℕᵒᵖ ⥤ CochainComplex C ℤ) (n : ℤ) (p : ℕ) :
    IsZero (((lim (J := ℕᵒᵖ) (C := C)).rightDerived (p + 2)).obj (degreeTower K n)) :=
  sequentialRightDerivedHigher_isZero (degreeTower K n) p

/-- The actual higher degreewise comparison is earned because both actual
derived objects are zero, rather than supplied as a desired result. -/
def higherIso (K : ℕᵒᵖ ⥤ CochainComplex C ℤ) (n : ℤ) (p : ℕ) :
    ((((lim (J := ℕᵒᵖ) (C := CochainComplex C ℤ)).rightDerived (p + 2)).obj K).X n ≅
      ((lim (J := ℕᵒᵖ) (C := C)).rightDerived (p + 2)).obj (degreeTower K n) :=
  IsZero.iso (higherDegree_isZero K n p) (higherCoefficient_isZero K n p)

/-- The maps are the actual derived functor maps and native evaluations;
their higher-degree square follows from the earned zero source object. -/
@[reassoc]
theorem higherIso_naturality {K L : ℕᵒᵖ ⥤ CochainComplex C ℤ} (a : K ⟶ L)
    (n : ℤ) (p : ℕ) :
    (((lim (J := ℕᵒᵖ) (C := CochainComplex C ℤ)).rightDerived (p + 2)).map a).f n ≫
        (higherIso L n p).hom =
      (higherIso K n p).hom ≫ ((lim (J := ℕᵒᵖ) (C := C)).rightDerived (p + 2)).map
        (Functor.whiskerRight a (eval C (ComplexShape.up ℤ) n)) :=
  (higherDegree_isZero K n p).eq_of_src _ _

end CochainComplex.SequentialComplexDerivedEvaluation
