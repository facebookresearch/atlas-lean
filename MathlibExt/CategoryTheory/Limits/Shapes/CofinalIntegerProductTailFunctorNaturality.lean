/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.CofinalIntegerProductTailFunctorComparison

/-!
# Coefficient and functor naturality of the full cofinal-tail product comparison

The actual comparisons on both chosen product levels commute with family
morphisms and with arbitrary transformations between additive functors.
The proof uses the existing generic Roos product comparison squares and
the tail-coordinate squares, retaining the original tower coefficient maps.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory

universe u v uD vD

namespace CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCountableProducts C]
    {D : Type uD} [Category.{vD} D] [Preadditive D] [HasCountableProducts D]
    (H : C ⥤ D) [H.Additive] {A B : ℤ → C} (c : ℕ → ℤ) (hc : Monotone c)

/-- Family coefficients commute with the comparison on both original product levels. -/
theorem cofinalIntegerProductTailProductComparison_coefficient
    (α : ∀ s, A s ⟶ B s) :
    H.map (sequentialProductMap (cofinalIntegerProductTailCoefficientMap c hc α)) ≫
        cofinalIntegerProductTailProductComparison H B c hc =
      cofinalIntegerProductTailProductComparison H A c hc ≫
        sequentialProductMap
          (cofinalIntegerProductTailCoefficientMap c hc (fun s => H.map (α s))) := by
  let f := cofinalIntegerProductTailCoefficientMap c hc α
  let g := cofinalIntegerProductTailCoefficientMap c hc (fun s => H.map (α s))
  let γA := cofinalIntegerProductTailFunctorComparison H A c hc
  let γB := cofinalIntegerProductTailFunctorComparison H B c hc
  let TA := cofinalIntegerProductTailTower A c hc
  let TB := cofinalIntegerProductTailTower B c hc
  have h : Functor.whiskerRight f H ≫ γB = γA ≫ g :=
    cofinalIntegerProductTailFunctorComparison_coefficient H c hc α
  change H.map (sequentialProductMap f) ≫
      (SequentialRoos.productComparison H TB ≫ sequentialProductMap γB) =
    (SequentialRoos.productComparison H TA ≫ sequentialProductMap γA) ≫
      sequentialProductMap g
  calc
    H.map (sequentialProductMap f) ≫
        (SequentialRoos.productComparison H TB ≫ sequentialProductMap γB) =
        (H.map (sequentialProductMap f) ≫ SequentialRoos.productComparison H TB) ≫
          sequentialProductMap γB := (Category.assoc _ _ _).symm
    _ = (SequentialRoos.productComparison H TA ≫
        sequentialProductMap (Functor.whiskerRight f H)) ≫ sequentialProductMap γB := by
      rw [SequentialRoos.productComparison_naturality]
    _ = SequentialRoos.productComparison H TA ≫
        sequentialProductMap (Functor.whiskerRight f H ≫ γB) := by
      rw [Category.assoc, sequentialProductMap_comp]
    _ = SequentialRoos.productComparison H TA ≫ sequentialProductMap (γA ≫ g) := by
      rw [h]
    _ = (SequentialRoos.productComparison H TA ≫ sequentialProductMap γA) ≫
        sequentialProductMap g := by
      rw [← sequentialProductMap_comp, ← Category.assoc]

variable {H} {J : C ⥤ D} [J.Additive] (A)

/-- Functor transformations commute with the actual cofinal tail-comparison morphism. -/
theorem cofinalIntegerProductTailFunctorComparison_transformation (τ : H ⟶ J) :
    Functor.whiskerLeft (cofinalIntegerProductTailTower A c hc) τ ≫
        cofinalIntegerProductTailFunctorComparison J A c hc =
      cofinalIntegerProductTailFunctorComparison H A c hc ≫
        cofinalIntegerProductTailCoefficientMap c hc (fun s => τ.app (A s)) := by
  ext i
  exact integerProductTail_piComparison_transformation A τ (c i.unop)

/-- Functor transformations commute with the comparison on both original product levels. -/
theorem cofinalIntegerProductTailProductComparison_transformation (τ : H ⟶ J) :
    τ.app (sequentialProduct (cofinalIntegerProductTailTower A c hc)) ≫
        cofinalIntegerProductTailProductComparison J A c hc =
      cofinalIntegerProductTailProductComparison H A c hc ≫
        sequentialProductMap
          (cofinalIntegerProductTailCoefficientMap c hc (fun s => τ.app (A s))) := by
  let T := cofinalIntegerProductTailTower A c hc
  let γH := cofinalIntegerProductTailFunctorComparison H A c hc
  let γJ := cofinalIntegerProductTailFunctorComparison J A c hc
  let f := cofinalIntegerProductTailCoefficientMap c hc (fun s => τ.app (A s))
  have h : Functor.whiskerLeft T τ ≫ γJ = γH ≫ f :=
    cofinalIntegerProductTailFunctorComparison_transformation c hc A τ
  change τ.app (sequentialProduct T) ≫
      (SequentialRoos.productComparison J T ≫ sequentialProductMap γJ) =
    (SequentialRoos.productComparison H T ≫ sequentialProductMap γH) ≫
      sequentialProductMap f
  calc
    τ.app (sequentialProduct T) ≫
        (SequentialRoos.productComparison J T ≫ sequentialProductMap γJ) =
        (τ.app (sequentialProduct T) ≫ SequentialRoos.productComparison J T) ≫
          sequentialProductMap γJ := (Category.assoc _ _ _).symm
    _ = (SequentialRoos.productComparison H T ≫
        sequentialProductMap (Functor.whiskerLeft T τ)) ≫ sequentialProductMap γJ := by
      rw [SequentialRoos.productComparison_transformation]
    _ = SequentialRoos.productComparison H T ≫
        sequentialProductMap (Functor.whiskerLeft T τ ≫ γJ) := by
      rw [Category.assoc, sequentialProductMap_comp]
    _ = SequentialRoos.productComparison H T ≫ sequentialProductMap (γH ≫ f) := by
      rw [h]
    _ = (SequentialRoos.productComparison H T ≫ sequentialProductMap γH) ≫
        sequentialProductMap f := by
      rw [← sequentialProductMap_comp, ← Category.assoc]

end CategoryTheory.Limits
