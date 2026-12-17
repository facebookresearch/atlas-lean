/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedHomotopyModels
public import MathlibExt.Algebra.Homology.KInjective.CanonicalModelFamilies

/-!
# Native right-derived computation on an original diagram of models

The original diagram and pointwise quasi-isomorphisms into chosen
K-injective objects determine a model functor through canonical
maps. The actual native right-derived comparison is natural on
that whole diagram. Its unit reader retains the original natural
model coaugmentation, rather than a supplied final derived square.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe uC vC uD vD wC wD uJ vJ

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C] [EnoughInjectives C]
    [HasDerivedCategory.{wC} C]
    {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
    {J : Type uJ} [Category.{vJ} J]
    (F : C ⥤ D) [F.Additive]
    (A : J ⥤ HomotopyCategory.Plus C)
    (I : J → HomotopyCategory.Plus C) [∀ j, (I j).obj.as.IsKInjective]
    (α : ∀ j, A.obj j ⟶ I j)
    (hα : ∀ j, HomotopyCategory.Plus.quasiIso C (α j))

/-- The constructed model diagram computes the original native derived diagram. -/
def rightDerivedFunctorPlusModelDiagramIso :
    (A ⋙ DerivedCategory.Plus.Qh) ⋙ F.rightDerivedFunctorPlus ≅
      (HomotopyCategory.Plus.canonicalModelFunctor A I α hα ⋙
        F.mapHomotopyCategoryPlus) ⋙ DerivedCategory.Plus.Qh :=
  NatIso.ofComponents
    (fun j => rightDerivedFunctorPlusHomotopyModelIso F (A.obj j) (I j) (α j) (hα j))
    (fun j k f => rightDerivedFunctorPlusHomotopyModelIso_canonical_map F
      (A.obj j) (A.obj k) (I j) (I k) (α j) (hα j) (α k) (hα k) (A.map f))

/-- The original natural coaugmentation is the actual derived-unit reader of every component. -/
@[reassoc]
theorem rightDerivedFunctorPlusModelDiagramIso_app_unit (j : J) :
    (rightDerivedFunctorPlusModelDiagramIso F A I α hα).hom.app j ≫
        F.rightDerivedFunctorPlusUnith.app (I j) =
      F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Qh.map (α j)) :=
  rightDerivedFunctorPlusHomotopyModelIso_hom_unit F (A.obj j) (I j) (α j) (hα j)

/-- The actual canonical model transition computes every original diagram morphism. -/
@[reassoc]
theorem rightDerivedFunctorPlusModelDiagramIso_map {j k : J} (f : j ⟶ k) :
    F.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Qh.map (A.map f)) ≫
        (rightDerivedFunctorPlusModelDiagramIso F A I α hα).hom.app k =
      (rightDerivedFunctorPlusModelDiagramIso F A I α hα).hom.app j ≫
        DerivedCategory.Plus.Qh.map (F.mapHomotopyCategoryPlus.map
          ((HomotopyCategory.Plus.canonicalModelFunctor A I α hα).map f)) :=
  (rightDerivedFunctorPlusModelDiagramIso F A I α hα).hom.naturality f

end CategoryTheory.Functor
