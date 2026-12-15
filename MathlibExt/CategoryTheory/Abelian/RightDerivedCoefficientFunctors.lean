/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/- Authors: @toskua -/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusSingleCoefficient
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.Tactic

/-!
# Right-derived coefficient functors on the native additive-functor category

The native category C ⥤+ D bundles the original additive coefficient
functors. Native ordinary and bounded-below right derivation give functors
on this category, with the original native derived transformations on
morphisms. The original singleton comparison is a natural isomorphism
between their single-object homology and ordinary degree-p families.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory Limits

namespace CategoryTheory.Functor

universe uC vC wC uD vD wD

variable (C : Type uC) [Category.{vC} C] [Abelian C] [EnoughInjectives C]
  (D : Type uD) [Category.{vD} D] [Abelian D]

/-- Ordinary right derivation is a functor on the original native
category of additive coefficient functors. -/
def rightDerivedCoefficientFunctor (p : ℕ) : (C ⥤+ D) ⥤ (C ⥤ D) where
  obj F := F.obj.rightDerived p
  map f := NatTrans.rightDerived f.hom p
  map_id F := NatTrans.rightDerived_id F.obj p
  map_comp f g := NatTrans.rightDerived_comp f.hom g.hom p

/-- The original coefficient object is retained by the derived family. -/
@[simp]
theorem rightDerivedCoefficientFunctor_obj (F : C ⥤+ D) (p : ℕ) :
    (rightDerivedCoefficientFunctor C D p).obj F = F.obj.rightDerived p := rfl

/-- Its original morphism is the native ordinary derived transformation. -/
@[simp]
theorem rightDerivedCoefficientFunctor_map
    {F G : C ⥤+ D} (f : F ⟶ G) (p : ℕ) :
    (rightDerivedCoefficientFunctor C D p).map f = NatTrans.rightDerived f.hom p := rfl

section Plus

variable [HasDerivedCategory.{wC} C] [HasDerivedCategory.{wD} D]

/-- Bounded-below right derivation is a functor on the original native
additive coefficient category. -/
def rightDerivedPlusCoefficientFunctor :
    (C ⥤+ D) ⥤ (DerivedCategory.Plus C ⥤ DerivedCategory.Plus D) where
  obj F := F.obj.rightDerivedFunctorPlus
  map f := f.hom.rightDerivedFunctorPlus
  map_id F := NatTrans.rightDerivedFunctorPlus_id F.obj
  map_comp f g := NatTrans.rightDerivedFunctorPlus_comp f.hom g.hom

/-- Its original coefficient object is the actual native derived functor. -/
@[simp]
theorem rightDerivedPlusCoefficientFunctor_obj (F : C ⥤+ D) :
    (rightDerivedPlusCoefficientFunctor C D).obj F = F.obj.rightDerivedFunctorPlus := rfl

/-- Its original morphism is the actual native bounded-below derived transformation. -/
@[simp]
theorem rightDerivedPlusCoefficientFunctor_map {F G : C ⥤+ D} (f : F ⟶ G) :
    (rightDerivedPlusCoefficientFunctor C D).map f = f.hom.rightDerivedFunctorPlus := rfl

/-- Original degree-p homology of the actual derived singleton is a
functor of the original additive coefficient functor. -/
def rightDerivedSingletonCoefficientFunctor (p : ℕ) : (C ⥤+ D) ⥤ (C ⥤ D) :=
  rightDerivedPlusCoefficientFunctor C D ⋙
    (Functor.whiskeringRight (DerivedCategory.Plus C) (DerivedCategory.Plus D) D).obj
      (DerivedCategory.Plus.homologyFunctor D (p : ℤ)) ⋙
    (Functor.whiskeringLeft C (DerivedCategory.Plus C) D).obj
      (DerivedCategory.Plus.singleFunctor C 0)

/-- The existing original singleton comparison is natural in the
native category of additive coefficient functors. -/
def rightDerivedSingletonCoefficientNatIso (p : ℕ) :
    rightDerivedSingletonCoefficientFunctor C D p ≅ rightDerivedCoefficientFunctor C D p :=
  NatIso.ofComponents (fun F => F.obj.rightDerivedFunctorPlusSingleIso p)
    (fun f => rightDerivedFunctorPlusSingleIso_coefficient f.hom p)

/-- Every original coefficient retains the existing singleton reader. -/
@[simp]
theorem rightDerivedSingletonCoefficientNatIso_app (F : C ⥤+ D) (p : ℕ) :
    (rightDerivedSingletonCoefficientNatIso C D p).app F =
      F.obj.rightDerivedFunctorPlusSingleIso p := rfl

end Plus

end CategoryTheory.Functor
