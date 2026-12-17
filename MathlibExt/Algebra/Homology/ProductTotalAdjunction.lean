/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ProductTotalFunctorComparison
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# An actual right adjunction and the original product total

Native right-adjoint limit preservation supplies the countable-product
preservation used by the existing product-total comparison. In abelian
categories the same finite-limit preservation gives additivity. Thus
an actual right adjunction supplies the comparison and its original
projection reader, without an exactness hypothesis on the right adjoint.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

universe u v uD vD

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] [Abelian C]
    {D : Type uD} [Category.{vD} D] [Abelian D]

/-- A given right adjunction earns countable-product preservation through native limits. -/
theorem preservesCountableProducts_of_rightAdjunction
    (L : D ⥤ C) (F : C ⥤ D) (adj : L ⊣ F) :
    ∀ (J : Type) [Countable J], PreservesLimitsOfShape (Discrete J) F := by
  haveI : PreservesLimitsOfSize.{0, 0} F := adj.rightAdjoint_preservesLimits
  intro J _
  infer_instance

/-- Finite-limit preservation of the actual right adjoint gives its additive structure. -/
theorem additive_of_rightAdjunction (L : D ⥤ C) (F : C ⥤ D) (adj : L ⊣ F) :
    F.Additive := by
  haveI : PreservesLimitsOfSize.{0, 0} F := adj.rightAdjoint_preservesLimits
  haveI : PreservesFiniteLimits F := by infer_instance
  exact (preservesFiniteLimits_le_additiveFunctor C D) F (by
    simpa only [ObjectProperty.preservesFiniteLimits_iff] using
      (inferInstance : PreservesFiniteLimits F))

end CategoryTheory.Functor

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCountableProducts C]
    {D : Type uD} [Category.{vD} D] [Abelian D] [HasCountableProducts D]
    [TotalComplexShape (.down ℤ) (.down ℤ) (.down ℤ)]
    (L : D ⥤ C) (F : C ⥤ D) (adj : L ⊣ F)

def productTotalAdjunction_additive : F.Additive :=
  Functor.additive_of_rightAdjunction L F adj

/-- The actual right adjunction supplies the natural product-total comparison. -/
def mapProductTotalNatIsoOfAdjunction :=
  letI : F.Additive := productTotalAdjunction_additive L F adj
  mapProductTotalNatIso F (Functor.preservesCountableProducts_of_rightAdjunction L F adj)

/-- The actual right adjunction supplies the comparison for the same original total. -/
def mapProductTotalIsoOfAdjunction (M : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ)) :
    letI : F.Additive := productTotalAdjunction_additive L F adj
    (F.mapHomologicalComplex (.up ℤ)).obj ((M.total (.down ℤ)).unop) ≅
      ((mapBicomplex F.op M).total (.down ℤ)).unop :=
  letI : F.Additive := productTotalAdjunction_additive L F adj
  mapProductTotalIso F (Functor.preservesCountableProducts_of_rightAdjunction L F adj) M

/-- The earned comparison retains the original product projection under the right adjoint. -/
@[reassoc]
theorem mapProductTotalIsoOfAdjunction_hom_projection
    (M : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ)) (p q n : ℤ)
    (hpq : ComplexShape.π (.down ℤ) (.down ℤ) (.down ℤ) (p, q) = n) :
    letI : F.Additive := productTotalAdjunction_additive L F adj
    (mapProductTotalIsoOfAdjunction L F adj M).hom.f n ≫
        ((mapBicomplex F.op M).ιTotal (.down ℤ) p q n hpq).unop =
      F.map ((M.ιTotal (.down ℤ) p q n hpq).unop) :=
  letI : F.Additive := productTotalAdjunction_additive L F adj
  mapProductTotalIso_hom_projection F
    (Functor.preservesCountableProducts_of_rightAdjunction L F adj) M p q n hpq

/-- The same comparison gives homology of the actual right-adjoint product-total model. -/
def mapProductTotalHomologyIsoOfAdjunction
    (M : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ)) (n : ℤ) :
    letI : F.Additive := productTotalAdjunction_additive L F adj
    ((F.mapHomologicalComplex (.up ℤ)).obj ((M.total (.down ℤ)).unop)).homology n ≅
      (((mapBicomplex F.op M).total (.down ℤ)).unop).homology n :=
  letI : F.Additive := productTotalAdjunction_additive L F adj
  mapProductTotalHomologyIso F
    (Functor.preservesCountableProducts_of_rightAdjunction L F adj) M n

end HomologicalComplex₂
