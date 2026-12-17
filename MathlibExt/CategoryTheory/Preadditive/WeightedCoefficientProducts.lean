/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Atlas contributors
-/
module

public import MathlibExt.CategoryTheory.Preadditive.WeightedCoefficientKernelRetract
public import Mathlib.CategoryTheory.Limits.Shapes.Products

/-!
# Actual coefficient retracts inside native product functors

For a family of coefficient functors $F_i:C\to D$ and the indicated products in $D$,
use the canonical native composite of $\operatorname{Functor.pi'}$ and the product functor.
Its original projections and zero-coordinate inclusions make every $F_i$ a natural retract.
The product preserves zero morphisms or is additive when its components are. Any native
retract-stable morphism property is reflected from a product image to each component image.
All constructions use the original chosen products; finite families are included.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Limits.WeightedKernel

universe uC vC uD vD uI

variable {C : Type uC} [Category.{vC} C]
variable {D : Type uD} [Category.{vD} D]
variable {I : Type uI} [HasProductsOfShape I D] (F : I → (C ⥤ D))

/-- **The native product coefficient functor has its original component projection.**
For $F_i:C\to D$ and the indicated products in $D$, the canonical composite sends
$X$ to $\prod_iF_i(X)$. Its $i$th projection is the original native product projection,
whose naturality is the characteristic equation of the native product map.

Source: derived here.
-/
def coefficientProductProjection (i : I) :
    Functor.pi' F ⋙ (Pi.functor I : (I → D) ⥤ D) ⟶ F i where
  app X := Pi.π (fun j => (F j).obj X) i
  naturality {X Y} f := by
    change Pi.map (fun j => (F j).map f) ≫ Pi.π (fun j => (F j).obj Y) i =
      Pi.π (fun j => (F j).obj X) i ≫ (F i).map f
    exact Pi.map_π _ i

/-- **A component enters the actual product through its original coordinate.**
For categories with zero morphisms in $D$, each $F_i(X)$ enters $\prod_jF_j(X)$ by
identity in coordinate $i$ and zero in all other coordinates. Native product lifts and
zero composition prove naturality without a new product or a supplied square premise.

Source: derived here.
-/
def coefficientProductInclusion [HasZeroMorphisms D] (i : I) :
    F i ⟶ Functor.pi' F ⋙ (Pi.functor I : (I → D) ⥤ D) := by
  classical
  refine { app := fun X => Pi.lift (Pi.single i (𝟙 ((F i).obj X)))
           naturality := ?_ }
  intro X Y f
  apply Pi.hom_ext
  intro j
  simp only [Category.assoc, Pi.map_π, Pi.lift_comp_π, Pi.lift_comp_π_assoc]
  by_cases h : j = i
  · subst j
    simp
  · simp [Pi.single_apply, h]

/-- **Each original coefficient functor is a natural retract of the native product.**
For $F_i:C\to D$ with the indicated products and zero morphisms in $D$, coordinate
inclusion followed by coordinate projection is the identity on $F_i$. This is a native
retract of coefficient functors, not an assumed comparison of their mapped outcomes.

Source: derived here.
-/
def coefficientProductRetract [HasZeroMorphisms D] (i : I) :
    Retract (F i) (Functor.pi' F ⋙ (Pi.functor I : (I → D) ⥤ D)) where
  i := coefficientProductInclusion F i
  r := coefficientProductProjection F i
  retract := by
    apply NatTrans.ext
    intro X
    change Pi.lift (Pi.single i (𝟙 ((F i).obj X))) ≫
      Pi.π (fun j => (F j).obj X) i = 𝟙 ((F i).obj X)
    simp only [Pi.lift_comp_π, Pi.single_eq_same]

/-- **The canonical product coefficient functor preserves zero morphisms componentwise.**
For categories with zero morphisms and zero-preserving $F_i:C\to D$, the native product
coefficient functor maps every original zero arrow to zero. The original projections
verify the equality, independently of kernel preservation or exactness.

Source: derived here.
-/
theorem coefficientProduct_preservesZero [HasZeroMorphisms C] [HasZeroMorphisms D]
    [∀ i, (F i).PreservesZeroMorphisms] :
    (Functor.pi' F ⋙ (Pi.functor I : (I → D) ⥤ D)).PreservesZeroMorphisms where
  map_zero X Y := by
    change Pi.map (fun i => (F i).map (0 : X ⟶ Y)) = 0
    apply Pi.hom_ext
    intro i
    simp only [Pi.map_π, Functor.map_zero, comp_zero, zero_comp]

/-- **The canonical product coefficient functor is additive componentwise.**
For preadditive $C,D$, additive $F_i:C\to D$ and the indicated products in $D$, the
native product coefficient functor respects the original addition on each Hom group.
The proof uses only native projection equations and bilinear composition.

Source: derived here.
-/
theorem coefficientProduct_additive [Preadditive C] [Preadditive D]
    [∀ i, (F i).Additive] :
    (Functor.pi' F ⋙ (Pi.functor I : (I → D) ⥤ D)).Additive where
  map_add {X Y f g} := by
    change Pi.map (fun i => (F i).map (f + g)) =
      Pi.map (fun i => (F i).map f) + Pi.map (fun i => (F i).map g)
    apply Pi.hom_ext
    intro i
    simp only [Pi.map_π, Preadditive.add_comp, Functor.map_add, Preadditive.comp_add]

/-- **A product coefficient image reflects every native retract-stable morphism property.**
For $F_i:C\to D$ with products and zero morphisms in $D$, let $P$ be a morphism property
stable under native retracts. If the product image of an original $f:X\to Y$ satisfies
$P$, then every component image $F_i(f)$ satisfies $P$, through its original coordinate
retract. Monomorphisms, epimorphisms and isomorphisms are instances of this statement.

Source: derived here.
-/
theorem coefficientProduct_reflects [HasZeroMorphisms D]
    (P : MorphismProperty D) [P.IsStableUnderRetracts] (i : I)
    {X Y : C} (f : X ⟶ Y)
    (h : P ((Functor.pi' F ⋙ (Pi.functor I : (I → D) ⥤ D)).map f)) :
    P ((F i).map f) :=
  MorphismProperty.of_retract
    (((coefficientProductRetract F i).map (Functor.mapArrowFunctor C D)).app (Arrow.mk f)) h

end CategoryTheory.Limits.WeightedKernel
