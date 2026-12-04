/-
Copyright (c) 2026 Tsutomu Okano. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tsutomu Okano, Avocado
-/
module

import MathlibExt.CategoryTheory.Monoidal.Pointed.Free
import MathlibExt.CategoryTheory.Monoidal.PushoutProductFunctor
import MathlibExt.Topology.Category.PointedCGWH.Closed

/-!
# Clients of the actual pointed CGWH smash and free-basepoint factories

The examples use independent probe and carrier universes, the native point,
the selected smash dictionary and its actual based internal-Hom adjunction.
-/

open CategoryTheory CategoryTheory.Limits Topology MonoidalCategory

universe u v u₁ v₁ u₂ v₂

noncomputable section

example : MonoidalCategory PointedCGWH.{u, v} :=
  PointedCGWH.instMonoidalCategory

example : SymmetricCategory PointedCGWH.{u, v} :=
  PointedCGWH.instSymmetricCategory

example : MonoidalClosed PointedCGWH.{u, v} :=
  PointedCGWH.instMonoidalClosed

example (X : PointedCGWH.{u, v}) :
    PointedCGWH.smash.obj X ⊣ PointedCGWH.basedInternalHom X :=
  PointedCGWH.smashBasedHomAdjunction X

example (X : PointedCGWH.{u, v}) :
    PointedCGWH.basedEval X = (PointedCGWH.smashBasedHomAdjunction X).counit :=
  rfl

example (X Y Z : PointedCGWH.{u, v}) (f : (PointedCGWH.smash.obj X).obj Y ⟶ Z) :
    ((PointedCGWH.smashBasedHomAdjunction X).homEquiv Y Z).symm
      ((PointedCGWH.smashBasedHomAdjunction X).homEquiv Y Z f) = f :=
  ((PointedCGWH.smashBasedHomAdjunction X).homEquiv Y Z).symm_apply_apply f

example (X Y : PointedCGWH.{u, v}) :
    IsClosedEmbedding (ConcreteCategory.hom
      (CategoryTheory.Pointed.smashPresentation CGWH.point CGWH.point_isTerminal X Y).1.right) :=
  PointedCGWH.wedgeToProduct_isClosedEmbedding X Y

-- The free-point factory is strong monoidal for this actual native smash dictionary.
example :
    letI : BraidedCategory CGWH.{u, v} := CGWH.cartesianBraidedCategory.{u, v}
    letI : SymmetricCategory CGWH.{u, v} := CartesianMonoidalCategory.toSymmetricCategory
    (Under.costar CGWH.point.{u, v}).CoreMonoidal := by
  letI : BraidedCategory CGWH.{u, v} := CGWH.cartesianBraidedCategory.{u, v}
  letI : SymmetricCategory CGWH.{u, v} := CartesianMonoidalCategory.toSymmetricCategory
  exact CategoryTheory.Pointed.costarCoreMonoidal CGWH.point CGWH.point_isTerminal

-- The mapped pushout-product comparison has the specified tensor comparison on its target.
example {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [HasPushouts C]
    {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [HasPushouts D]
    (F : C ⥤ D) [F.IsLeftAdjoint] [F.Monoidal]
    {A B K L : C} (i : A ⟶ B) (j : K ⟶ L) :
    (F.mapArrowPushoutProductIso i j).hom.right = (Functor.Monoidal.μIso F B L).inv :=
  rfl

example {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [HasPushouts C]
    {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [HasPushouts D]
    (F : C ⥤ D) [F.IsLeftAdjoint] [F.Monoidal]
    {A B K L : C} (i : A ⟶ B) (j : K ⟶ L) :
    (F.mapArrowPushoutProductIso i j).inv.right = (Functor.Monoidal.μIso F B L).hom :=
  rfl

-- The actual native quotient identifies precisely equality and the collapsed wedge.
example (X Y : PointedCGWH.{u, v})
    (x y : (Under.mk (CartesianMonoidalCategory.lift X.hom Y.hom) :
      PointedCGWH.{u, v}).right) :
    (CategoryTheory.Pointed.smashPresentation CGWH.point CGWH.point_isTerminal X Y).2.1.inl x =
        (CategoryTheory.Pointed.smashPresentation CGWH.point CGWH.point_isTerminal X Y).2.1.inl y ↔
      x = y ∨
        (x ∈ Set.range (ConcreteCategory.hom
            ((forget TopCat).map (CGWH.cgwhToTop.map
              (CategoryTheory.Pointed.smashPresentation
                CGWH.point CGWH.point_isTerminal X Y).1.right))) ∧
          y ∈ Set.range (ConcreteCategory.hom
            ((forget TopCat).map (CGWH.cgwhToTop.map
              (CategoryTheory.Pointed.smashPresentation
                CGWH.point CGWH.point_isTerminal X Y).1.right)))) :=
  PointedCGWH.smashQuotient_eq_iff X Y x y
