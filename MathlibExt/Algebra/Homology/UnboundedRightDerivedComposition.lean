/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.UnboundedRightDerivedExact

/-!
# Unbounded right derivation followed by exact coefficients

Let F : C→D be additive and G : D→E exact and additive. The original
cochain composition isomorphism and native units give an actual composed
unit for RG∘RF. On the constructed C-models the RF unit is invertible by
K-injectivity, while the RG unit is invertible on every coefficient complex
by exactness of G. The generic derivability theorem therefore earns the
right-derived property of this actual composed functor and its comparison
with R(G∘F).

In particular F may be ordinary inverse limit. Exactness is required of the
outer coefficient functor, with no assumption that F preserves original
quasi-isomorphisms or that its model image is K-injective in D.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

namespace CochainComplex.UnboundedRightDerivedComposition

universe uC vC uD vD uE vE

variable {C : Type uC} [Category.{vC} C] [Abelian C] [EnoughInjectives C]
  [HasCountableProducts C] [CountableAB4Star C] [HasDerivedCategory C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [EnoughInjectives D]
  [HasCountableProducts D] [CountableAB4Star D] [HasDerivedCategory D]
  {E : Type uE} [Category.{vE} E] [Abelian E] [HasDerivedCategory E]
  (F : C ⥤ D) [F.Additive] (G : D ⥤ E) [G.Additive]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]

local instance : HasLimitsOfShape ℕᵒᵖ C := AbelianCountable.hasSequentialLimits
local instance : (UnboundedInjectiveModels.localizer (C := C)).IsRightDerivabilityStructure :=
  UnboundedInjectiveModelLocalization.isRightDerivabilityStructure

abbrev compound := UnboundedRightDerived.functor F ⋙ UnboundedRightDerived.functor G

/-- This is the original native cochain composition isomorphism. -/
def cochainComposition :
    F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ G.mapHomologicalComplex (ComplexShape.up ℤ) ≅
      (F ⋙ G).mapHomologicalComplex (ComplexShape.up ℤ) :=
  Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) (ComplexShape.up ℤ)

/-- The actual composed unit retains both original native units and the
original cochain composition map, with native associators. -/
def unitNat : UnboundedRightDerived.strictQ (F ⋙ G) ⟶ DerivedCategory.Q ⋙ compound F G :=
  Functor.whiskerRight (cochainComposition F G).inv DerivedCategory.Q ≫
    (Functor.associator (F.mapHomologicalComplex (ComplexShape.up ℤ))
      (G.mapHomologicalComplex (ComplexShape.up ℤ)) DerivedCategory.Q).hom ≫
    Functor.whiskerLeft (F.mapHomologicalComplex (ComplexShape.up ℤ)) (UnboundedRightDerived.unitNat G) ≫
    (Functor.associator (F.mapHomologicalComplex (ComplexShape.up ℤ))
      DerivedCategory.Q (UnboundedRightDerived.functor G)).inv ≫
    Functor.whiskerRight (UnboundedRightDerived.unitNat F) (UnboundedRightDerived.functor G) ≫
    (Functor.associator DerivedCategory.Q (UnboundedRightDerived.functor F)
      (UnboundedRightDerived.functor G)).hom

@[simp]
theorem unitNat_app (I : CochainComplex C ℤ) :
    (unitNat F G).app I = DerivedCategory.Q.map ((cochainComposition F G).inv.app I) ≫
      UnboundedRightDerived.unit G ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I) ≫
        (UnboundedRightDerived.functor G).map (UnboundedRightDerived.unit F I) := by
  simp only [unitNat, NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.associator_hom_app, Functor.associator_inv_app, Category.id_comp, Category.comp_id]

/-- Exactness of the outer coefficients gives computation on F(I) without
claiming that F preserves K-injectivity or injective degrees. -/
theorem unit_model_isIso (I : UnboundedInjectiveModels.Models (C := C)) :
    IsIso ((unitNat F G).app I.obj) := by
  haveI := UnboundedRightDerivedExact.unit_isIso G
    ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I.obj)
  rw [unitNat_app]
  infer_instance

theorem compound_isRightDerived : (compound F G).IsRightDerivedFunctor (unitNat F G)
    (UnboundedInjectiveModels.W (C := C)) :=
  (UnboundedRightDerived.modelsDerive (F ⋙ G)).isRightDerivedFunctor_of_isIso
    (unitNat F G) (unit_model_isIso F G)

/-- This comparison is the actual universal right-derived descent. -/
def comparison : UnboundedRightDerived.functor (F ⋙ G) ⟶ compound F G :=
  (UnboundedRightDerived.functor (F ⋙ G)).rightDerivedDesc
    (UnboundedRightDerived.unitNat (F ⋙ G)) (UnboundedInjectiveModels.W (C := C))
    (compound F G) (unitNat F G)

instance comparison_isIso : IsIso (comparison F G) :=
  ((UnboundedRightDerived.functor (F ⋙ G)).isRightDerivedFunctor_iff_isIso_rightDerivedDesc
    (UnboundedRightDerived.unitNat (F ⋙ G)) (UnboundedInjectiveModels.W (C := C))
    (compound F G) (unitNat F G)).mp (compound_isRightDerived F G)

def comparisonIso : UnboundedRightDerived.functor (F ⋙ G) ≅ compound F G := asIso (comparison F G)

@[reassoc]
theorem unit_comparison (I : CochainComplex C ℤ) :
    UnboundedRightDerived.unit (F ⋙ G) I ≫ (comparison F G).app (DerivedCategory.Q.obj I) =
      DerivedCategory.Q.map ((cochainComposition F G).inv.app I) ≫
        UnboundedRightDerived.unit G ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I) ≫
          (UnboundedRightDerived.functor G).map (UnboundedRightDerived.unit F I) := by
  rw [comparison, Functor.rightDerived_fac_app, unitNat_app]

@[reassoc]
theorem comparison_naturality {X Y : DerivedCategory C} (f : X ⟶ Y) :
    (UnboundedRightDerived.functor (F ⋙ G)).map f ≫ (comparison F G).app Y =
      (comparison F G).app X ≫ (UnboundedRightDerived.functor G).map
        ((UnboundedRightDerived.functor F).map f) := (comparison F G).naturality f

end CochainComplex.UnboundedRightDerivedComposition
