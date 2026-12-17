/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.KInjective.HomotopyModelMaps

/-!
# Functoriality of actual chosen K-injective models

An original diagram and pointwise quasi-isomorphisms into actual
K-injective model objects determine a model functor through native
canonical model maps. The original coaugmentation is a natural
transformation. Two choices of the model objects give an earned
natural Iso, with identity and composition inherited from the same
original map readers. No model-functor or naturality premise is supplied.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v w uJ vJ

namespace HomotopyCategory.Plus

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
    {J : Type uJ} [Category.{vJ} J]
    (A : J ⥤ HomotopyCategory.Plus C)
    (I : J → HomotopyCategory.Plus C) [∀ j, (I j).obj.as.IsKInjective]
    (α : ∀ j, A.obj j ⟶ I j) (hα : ∀ j, HomotopyCategory.Plus.quasiIso C (α j))

/-- The original diagram determines the actual functor on the chosen model objects. -/
def canonicalModelFunctor : J ⥤ HomotopyCategory.Plus C where
  obj j := I j
  map {j k} f := canonicalModelMap (A.obj j) (A.obj k) (I j) (I k)
    (α j) (hα j) (α k) (A.map f)
  map_id j := by rw [A.map_id, canonicalModelMap_id]
  map_comp f g := by rw [A.map_comp, canonicalModelMap_comp]

/-- The original maps themselves are the natural model coaugmentation. -/
def canonicalModelCoaugmentation : A ⟶ canonicalModelFunctor A I α hα where
  app j := α j
  naturality j k f := (canonicalModelMap_square
    (A.obj j) (A.obj k) (I j) (I k) (α j) (hα j) (α k) (A.map f)).symm

/-- The original pointwise localization reader retains every actual model transition. -/
@[reassoc]
theorem canonicalModelFunctor_map_Qh {j k : J} (f : j ⟶ k) :
    letI : IsIso (DerivedCategory.Plus.Qh.map (α j)) :=
      Localization.inverts DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso C)
        (α j) (hα j)
    DerivedCategory.Plus.Qh.map ((canonicalModelFunctor A I α hα).map f) =
      inv (DerivedCategory.Plus.Qh.map (α j)) ≫
        DerivedCategory.Plus.Qh.map (A.map f) ≫ DerivedCategory.Plus.Qh.map (α k) :=
  canonicalModelMap_Qh (A.obj j) (A.obj k) (I j) (I k)
    (α j) (hα j) (α k) (A.map f)

variable (L : J → HomotopyCategory.Plus C) [∀ j, (L j).obj.as.IsKInjective]
    (β : ∀ j, A.obj j ⟶ L j) (hβ : ∀ j, HomotopyCategory.Plus.quasiIso C (β j))

/-- Actual pointwise model comparisons form the native natural comparison Iso. -/
def canonicalModelFunctorIso :
    canonicalModelFunctor A I α hα ≅ canonicalModelFunctor A L β hβ :=
  NatIso.ofComponents (fun j => canonicalModelIso (A.obj j) (I j) (L j)
    (α j) (hα j) (β j) (hβ j)) (by
      intro j k f
      let g := canonicalModelMap (A.obj j) (A.obj k) (I j) (L k)
        (α j) (hα j) (β k) (A.map f)
      have hl : (canonicalModelFunctor A I α hα).map f ≫
          (canonicalModelIso (A.obj k) (I k) (L k) (α k) (hα k) (β k) (hβ k)).hom = g := by
        apply canonicalModelMap_unique
        rw [← Category.assoc, canonicalModelMap_square, Category.assoc,
          canonicalModelIso_square]
      have hr : (canonicalModelIso (A.obj j) (I j) (L j)
          (α j) (hα j) (β j) (hβ j)).hom ≫
          (canonicalModelFunctor A L β hβ).map f = g := by
        apply canonicalModelMap_unique
        rw [← Category.assoc, canonicalModelIso_square, canonicalModelMap_square]
      exact hl.trans hr.symm)

/-- The comparison preserves the same original natural coaugmentation. -/
@[reassoc]
theorem canonicalModelFunctorIso_coaugmentation :
    canonicalModelCoaugmentation A I α hα ≫ (canonicalModelFunctorIso A I α hα L β hβ).hom =
      canonicalModelCoaugmentation A L β hβ := by
  apply NatTrans.ext
  intro j
  exact canonicalModelIso_square (A.obj j) (I j) (L j) (α j) (hα j) (β j) (hβ j)

end HomotopyCategory.Plus
