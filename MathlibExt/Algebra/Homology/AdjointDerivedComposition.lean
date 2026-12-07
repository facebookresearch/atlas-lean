/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.AdjointInjectiveModels
public import MathlibExt.Algebra.Homology.UnboundedRightDerivedComposition

/-!
# Derived composition after an earned K-injective right adjoint

Suppose F : C→D is the additive right adjoint of an exact additive functor,
and G : D→E is additive. The actual F-image of every C-model is K-injective
in D. Thus the original RG unit computes that image. The original RF unit
also computes the C-model, so the previously constructed native composed
unit is invertible on the actual models.

Native generic derivability earns the right-derived property of RG∘RF and
the actual universal comparison R(G∘F)→RG∘RF. Here the inner right adjoint
supplies the model condition; no exactness of G or output composition
equivalence is assumed. The original native unit factors are reused.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CochainComplex.AdjointDerivedComposition

universe uC vC uD vD uE vE

variable {C : Type uC} [Category.{vC} C] [Abelian C] [EnoughInjectives C]
  [HasCountableProducts C] [CountableAB4Star C] [HasDerivedCategory C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [EnoughInjectives D]
  [HasCountableProducts D] [CountableAB4Star D] [HasDerivedCategory D]
  {E : Type uE} [Category.{vE} E] [Abelian E] [HasDerivedCategory E]
  {L : D ⥤ C} {F : C ⥤ D} [L.Additive] [F.Additive]
  (adj : L ⊣ F) [PreservesFiniteLimits L] [PreservesFiniteColimits L]
  (G : D ⥤ E) [G.Additive]

local instance : (UnboundedInjectiveModels.localizer (C := C)).IsRightDerivabilityStructure :=
  UnboundedInjectiveModelLocalization.isRightDerivabilityStructure

abbrev compound := UnboundedRightDerivedComposition.compound F G
abbrev unitNat := UnboundedRightDerivedComposition.unitNat F G

/-- The exact left adjoint earns computation of the outer unit on the
actual image model, without assuming that image condition. -/
theorem unit_model_isIso (I : UnboundedInjectiveModels.Models (C := C)) :
    IsIso ((unitNat (F := F) G).app I.obj) := by
  haveI := AdjointKInjectiveTransport.map_isKInjective adj I.obj
  haveI := UnboundedRightDerived.unit_isIso_of_isKInjective G
    ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I.obj)
  rw [UnboundedRightDerivedComposition.unitNat_app]
  infer_instance

theorem compound_isRightDerived : (compound (F := F) G).IsRightDerivedFunctor (unitNat (F := F) G)
    (UnboundedInjectiveModels.W (C := C)) :=
  (UnboundedRightDerived.modelsDerive (F ⋙ G)).isRightDerivedFunctor_of_isIso
    (unitNat (F := F) G) (unit_model_isIso adj G)

/-- The comparison is the original native universal descent of this
already constructed composed unit. -/
def comparison : UnboundedRightDerived.functor (F ⋙ G) ⟶ compound (F := F) G :=
  (UnboundedRightDerived.functor (F ⋙ G)).rightDerivedDesc
    (UnboundedRightDerived.unitNat (F ⋙ G)) (UnboundedInjectiveModels.W (C := C))
    (compound (F := F) G) (unitNat (F := F) G)

theorem comparison_isIso : IsIso (comparison (F := F) G) :=
  ((UnboundedRightDerived.functor (F ⋙ G)).isRightDerivedFunctor_iff_isIso_rightDerivedDesc
    (UnboundedRightDerived.unitNat (F ⋙ G)) (UnboundedInjectiveModels.W (C := C))
    (compound (F := F) G) (unitNat (F := F) G)).mp (compound_isRightDerived adj G)

def comparisonIso : UnboundedRightDerived.functor (F ⋙ G) ≅ compound (F := F) G :=
  letI := comparison_isIso adj G
  asIso (comparison (F := F) G)

@[reassoc]
theorem unit_comparisonNat :
    UnboundedRightDerived.unitNat (F ⋙ G) ≫
        Functor.whiskerLeft DerivedCategory.Q (comparison (F := F) G) = unitNat (F := F) G :=
  (UnboundedRightDerived.functor (F ⋙ G)).rightDerived_fac
    (UnboundedRightDerived.unitNat (F ⋙ G)) (UnboundedInjectiveModels.W (C := C))
    (compound (F := F) G) (unitNat (F := F) G)

@[reassoc]
theorem unit_comparison (I : CochainComplex C ℤ) :
    UnboundedRightDerived.unit (F ⋙ G) I ≫ (comparison (F := F) G).app (DerivedCategory.Q.obj I) =
      DerivedCategory.Q.map ((UnboundedRightDerivedComposition.cochainComposition F G).inv.app I) ≫
        UnboundedRightDerived.unit G ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I) ≫
          (UnboundedRightDerived.functor G).map (UnboundedRightDerived.unit F I) := by
  rw [comparison, Functor.rightDerived_fac_app, UnboundedRightDerivedComposition.unitNat_app]

@[reassoc]
theorem comparison_naturality {X Y : DerivedCategory C} (f : X ⟶ Y) :
    (UnboundedRightDerived.functor (F ⋙ G)).map f ≫ (comparison (F := F) G).app Y =
      (comparison (F := F) G).app X ≫ (UnboundedRightDerived.functor G).map
        ((UnboundedRightDerived.functor F).map f) := (comparison (F := F) G).naturality f

end CochainComplex.AdjointDerivedComposition
