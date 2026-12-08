/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.SequentialMilnorCoefficientNaturality
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Functorial coefficient comparison of actual Milnor sequences

The original Milnor construction is a functor on the full category of
inverse towers whose actual product difference is epic. Exact coefficient
change preserving products and sequential limits carries this category
to the corresponding target category. The three canonical coefficient
maps assemble into an earned natural isomorphism of Milnor functors.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe uC vC uD vD

namespace HomologicalComplex.SequentialMilnorCoefficients

variable (C : Type uC) [Category.{vC} C] [Abelian C]
  [HasCountableProducts C] [CountableAB4Star C] [HasLimitsOfShape ℕᵒᵖ C]

/-- The predicate retains the actual complex-level difference epimorphism. -/
def differenceIsEpi : ObjectProperty (ℕᵒᵖ ⥤ CochainComplex C ℤ) :=
  fun A => Epi (sequentialDifference A)

/-- The full category of actual towers admitted by the strict-limit
Milnor construction; its property is structural, not an output sequence. -/
abbrev MilnorTower := (differenceIsEpi C).FullSubcategory

/-- The existing actual Milnor maps assemble as a functor, preserving all
three original endpoint maps on every tower morphism. -/
def milnorFunctor (n : ℤ) : MilnorTower C ⥤ ShortComplex C where
  obj A := sequentialMilnorShortComplex A.obj A.property (n - 1) n (by omega)
  map {A B} f := sequentialMilnorShortComplexMap A.property B.property f.hom (n - 1) n (by omega)
  map_id A := sequentialMilnorShortComplexMap_id A.obj A.property (n - 1) n (by omega)
  map_comp {A B E} f g :=
    (sequentialMilnorShortComplexMap_comp A.property B.property E.property
      f.hom g.hom (n - 1) n (by omega))

variable {C}
  {D : Type uD} [Category.{vD} D] [Abelian D]
  [HasCountableProducts D] [CountableAB4Star D] [HasLimitsOfShape ℕᵒᵖ D]
  (Φ : C ⥤ D) [Φ.Additive] [PreservesFiniteLimits Φ] [PreservesFiniteColimits Φ]
  [PreservesLimitsOfShape (Discrete ℕ) Φ] [PreservesLimitsOfShape ℕᵒᵖ Φ]

local notation "F" => Φ.mapHomologicalComplex (.up ℤ)

/-- The native tower coefficient functor restricts to actual admitted
towers because its product comparison preserves the difference epimorphism. -/
def coefficientTowerFunctor : MilnorTower C ⥤ MilnorTower D :=
  (differenceIsEpi D).lift
    ((differenceIsEpi C).ι ⋙
      (whiskeringRight (ℕᵒᵖ) (CochainComplex C ℤ) (CochainComplex D ℤ)).obj F)
    (fun A => difference_epi Φ A.obj A.property)

/-- The underlying tower is the actual coefficient image. -/
@[simp]
theorem coefficientTowerFunctor_obj (A : MilnorTower C) :
    ((coefficientTowerFunctor Φ).obj A).obj = A.obj ⋙ F := rfl

/-- Its underlying map is the original native whiskered tower map. -/
@[simp]
theorem coefficientTowerFunctor_map {A B : MilnorTower C} (f : A ⟶ B) :
    ((coefficientTowerFunctor Φ).map f).hom = Functor.whiskerRight f.hom F := rfl

/-- The actual coefficient sequence maps assemble as a natural isomorphism
of Milnor functors. No sequence natural isomorphism is an input. -/
def milnorCoefficientNatIso (n : ℤ) :
    milnorFunctor C n ⋙ Φ.mapShortComplex ≅ coefficientTowerFunctor Φ ⋙ milnorFunctor D n :=
  NatIso.ofComponents (fun A => milnorIso Φ A.obj A.property n)
    (fun A B f => milnorMap_tower_naturality Φ f.hom n A.property B.property)

/-- Its component is the same actual coefficient map with its named
lim¹, limit-homology and current-limit formulas. -/
@[simp]
theorem milnorCoefficientNatIso_hom_app (n : ℤ) (A : MilnorTower C) :
    (milnorCoefficientNatIso Φ n).hom.app A = milnorMap Φ A.obj A.property n :=
  milnorIso_hom Φ A.obj A.property n

variable (Ψ : C ⥤ D) [Ψ.Additive] [PreservesFiniteLimits Ψ] [PreservesFiniteColimits Ψ]
  [PreservesLimitsOfShape (Discrete ℕ) Ψ] [PreservesLimitsOfShape ℕᵒᵖ Ψ]
  (τ : Φ ⟶ Ψ)

/-- A coefficient transformation acts on admitted towers through its
actual native cochain components, without being invertible itself. -/
def coefficientTowerTransformation : coefficientTowerFunctor Φ ⟶ coefficientTowerFunctor Ψ where
  app A := ObjectProperty.homMk
    (Functor.whiskerLeft A.obj (τ.mapHomologicalComplex (.up ℤ)))
  naturality A B f := by
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext k
    exact (τ.mapHomologicalComplex (.up ℤ)).naturality (f.hom.app k)

/-- The admitted tower component remains the original coefficient
transformation on that complete tower. -/
@[simp]
theorem coefficientTowerTransformation_hom_app (A : MilnorTower C) :
    ((coefficientTowerTransformation Φ Ψ τ).app A).hom =
      Functor.whiskerLeft A.obj (τ.mapHomologicalComplex (.up ℤ)) := rfl

/-- Coefficient transformations preserve the actual Milnor functor
components through the original map of admitted target towers. -/
@[reassoc]
theorem milnorCoefficientNatIso_coefficient_square (n : ℤ) (A : MilnorTower C) :
    ((milnorFunctor C n).obj A).mapNatTrans τ ≫
        (milnorCoefficientNatIso Ψ n).hom.app A =
      (milnorCoefficientNatIso Φ n).hom.app A ≫
        (milnorFunctor D n).map ((coefficientTowerTransformation Φ Ψ τ).app A) :=
  milnorMap_coefficient_naturality Φ Ψ τ A.obj A.property n

end HomologicalComplex.SequentialMilnorCoefficients
