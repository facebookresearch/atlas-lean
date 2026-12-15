/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/- Authors: @toskua -/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.NativePostnikovOrdinaryFamily
public import Mathlib.CategoryTheory.Functor.Currying
import Mathlib.Tactic

/-!
# Joint original-input and ordinary-coefficient Postnikov diagrams

Native uncurrying makes the actual E₂ and ordinary right-derived families
into functors on the product of the original additive coefficient category
and the original bounded-below derived input category. Their original
reader is a natural isomorphism of joint diagrams.

The source maps are the actual page coefficient map followed by the
original input page map. The target maps are the native ordinary derived
coefficient map followed by the original ordinary map on homology.
Both orders agree by their actual naturality squares.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory Limits
open scoped CategoryTheory.Prod

namespace CategoryTheory.Functor

universe uC vC wC uD vD wD

variable (C : Type uC) [Category.{vC} C] [Abelian C] [EnoughInjectives C]
  [HasDerivedCategory.{wC} C]
  (D : Type uD) [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]

/-- The actual native page-two terms form the joint coefficient/input diagram. -/
def nativePostnikovE2JointFunctor (p : ℕ) (q : ℤ) :
    ((C ⥤+ D) × DerivedCategory.Plus C) ⥤ D :=
  Functor.uncurry.obj (nativePostnikovE2CoefficientFunctor C D p q)

/-- The native ordinary derived values on original homology form the
joint coefficient/input diagram. -/
def nativePostnikovOrdinaryE2JointFunctor (p : ℕ) (q : ℤ) :
    ((C ⥤+ D) × DerivedCategory.Plus C) ⥤ D :=
  Functor.uncurry.obj (nativePostnikovOrdinaryE2CoefficientFunctor C D p q)

/-- Native uncurrying retains the original E₂ reader as a natural
isomorphism of the joint diagrams. -/
def nativePostnikovOrdinaryE2JointNatIso (p : ℕ) (q : ℤ) :
    nativePostnikovE2JointFunctor C D p q ≅
      nativePostnikovOrdinaryE2JointFunctor C D p q :=
  Functor.uncurry.mapIso (nativePostnikovOrdinaryE2CoefficientNatIso C D p q)

/-- The original joint page map uses actual coefficient and input maps. -/
@[simp]
theorem nativePostnikovE2JointFunctor_map
    {F G : C ⥤+ D} (f : F ⟶ G) {A B : DerivedCategory.Plus C} (u : A ⟶ B)
    (p : ℕ) (q : ℤ) :
    (nativePostnikovE2JointFunctor C D p q).map (f,u) =
      ((nativeRightDerivedPostnikovCoefficientPageNatTrans f.hom 2 (by omega)).app A).f
          ((p : ℤ),q) ≫
        ((nativeRightDerivedPostnikovPageFunctor G.obj 2 (by omega)).map u).f ((p : ℤ),q) := rfl

/-- The target joint map uses the native ordinary derived coefficient
transformation and the original ordinary derived input map. -/
@[simp]
theorem nativePostnikovOrdinaryE2JointFunctor_map
    {F G : C ⥤+ D} (f : F ⟶ G) {A B : DerivedCategory.Plus C} (u : A ⟶ B)
    (p : ℕ) (q : ℤ) :
    (nativePostnikovOrdinaryE2JointFunctor C D p q).map (f,u) =
      (NatTrans.rightDerived f.hom p).app ((DerivedCategory.Plus.homologyFunctor C q).obj A) ≫
        (G.obj.rightDerived p).map ((DerivedCategory.Plus.homologyFunctor C q).map u) := rfl

/-- Every original coefficient/input pair retains the existing ordinary
page-two reader, in the joint comparison. -/
@[simp]
theorem nativePostnikovOrdinaryE2JointNatIso_hom_app
    (F : C ⥤+ D) (A : DerivedCategory.Plus C) (p : ℕ) (q : ℤ) :
    (nativePostnikovOrdinaryE2JointNatIso C D p q).hom.app (F,A) =
      (nativeRightDerivedPostnikovOrdinaryE2NatIso F.obj p q).hom.app A := rfl

/-- The actual joint map commutes with the original ordinary reader. -/
@[reassoc]
theorem nativePostnikovOrdinaryE2JointNatIso_naturality
    {F G : C ⥤+ D} (f : F ⟶ G) {A B : DerivedCategory.Plus C} (u : A ⟶ B)
    (p : ℕ) (q : ℤ) :
    (nativePostnikovE2JointFunctor C D p q).map (f,u) ≫
        (nativePostnikovOrdinaryE2JointNatIso C D p q).hom.app (G,B) =
      (nativePostnikovOrdinaryE2JointNatIso C D p q).hom.app (F,A) ≫
        (nativePostnikovOrdinaryE2JointFunctor C D p q).map (f,u) :=
  (nativePostnikovOrdinaryE2JointNatIso C D p q).hom.naturality (f,u)

/-- Both orders of the actual coefficient/input page maps agree in the
original joint diagram. -/
theorem nativePostnikovE2JointFunctor_two_orders
    {F G : C ⥤+ D} (f : F ⟶ G) {A B : DerivedCategory.Plus C} (u : A ⟶ B)
    (p : ℕ) (q : ℤ) :
    ((nativePostnikovE2CoefficientFunctor C D p q).map f).app A ≫
        ((nativePostnikovE2CoefficientFunctor C D p q).obj G).map u =
      ((nativePostnikovE2CoefficientFunctor C D p q).obj F).map u ≫
        ((nativePostnikovE2CoefficientFunctor C D p q).map f).app B :=
  (((nativePostnikovE2CoefficientFunctor C D p q).map f).naturality u).symm

/-- Both orders of the native ordinary coefficient/input maps agree on
the original homology object. -/
theorem nativePostnikovOrdinaryE2JointFunctor_two_orders
    {F G : C ⥤+ D} (f : F ⟶ G) {A B : DerivedCategory.Plus C} (u : A ⟶ B)
    (p : ℕ) (q : ℤ) :
    (NatTrans.rightDerived f.hom p).app ((DerivedCategory.Plus.homologyFunctor C q).obj A) ≫
        (G.obj.rightDerived p).map ((DerivedCategory.Plus.homologyFunctor C q).map u) =
      (F.obj.rightDerived p).map ((DerivedCategory.Plus.homologyFunctor C q).map u) ≫
        (NatTrans.rightDerived f.hom p).app ((DerivedCategory.Plus.homologyFunctor C q).obj B) :=
  ((NatTrans.rightDerived f.hom p).naturality
    ((DerivedCategory.Plus.homologyFunctor C q).map u)).symm

end CategoryTheory.Functor
