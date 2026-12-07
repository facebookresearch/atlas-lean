/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import MathlibExt.CategoryTheory.Tricategory.Gray.Cubical.Whiskering
public import MathlibExt.CategoryTheory.Tricategory.Gray.Cubical.Additivity
public import MathlibExt.CategoryTheory.Tricategory.Gray.Cubical.AssociativityRectangle

import MathlibExt.CategoryTheory.Bicategory.Normalize.Using

/-!
# Associativity of the cubical product comparison

The comparison uses both original additivity laws for the positive mixed
interchanger and the given strict axis functors.
-/

@[expose] public section

namespace CategoryTheory.Gray.CubicalData

open Bicategory

universe w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] [Bicategory.Strict A]
  {B : Type u₂} [Bicategory.{w₂, v₂} B] [Bicategory.Strict B]
  {C : Type u₃} [Bicategory.{w₃, v₃} C] [Bicategory.Strict C]
  {obj : A → B → C} (F : CubicalData A B C obj)

omit [Bicategory.Strict C] in
/-- The complete associativity image on six primitive axis arrows. -/
theorem axisMap_associativity_eq {a₀ a₁ a₂ a₃ : A} {b₀ b₁ b₂ b₃ : B}
    (f₁ : a₀ ⟶ a₁) (g₁ : a₁ ⟶ a₂) (h₁ : a₂ ⟶ a₃)
    (f₂ : b₀ ⟶ b₁) (g₂ : b₁ ⟶ b₂) (h₂ : b₂ ⟶ b₃) :
    (F.right a₀).map ((f₂ ≫ g₂) ≫ h₂) ≫ (F.left b₃).map ((f₁ ≫ g₁) ≫ h₁) =
      (F.right a₀).map (f₂ ≫ g₂ ≫ h₂) ≫ (F.left b₃).map (f₁ ≫ g₁ ≫ h₁) :=
  congrArg₂ (fun j k => j ≫ k)
    (congrArg (F.right a₀).map (Bicategory.Strict.assoc f₂ g₂ h₂))
    (congrArg (F.left b₃).map (Bicategory.Strict.assoc f₁ g₁ h₁))

omit [Bicategory.Strict C] in
/-- The associativity equality with each image in its actual axis carrier. -/
theorem productMap_associativity_eq {p q r s : A × B}
    (f : p ⟶ q) (g : q ⟶ r) (h : r ⟶ s) :
    (F.right p.1).map ((f ≫ g) ≫ h).2 ≫ (F.left s.2).map ((f ≫ g) ≫ h).1 =
      (F.right p.1).map (f ≫ g ≫ h).2 ≫ (F.left s.2).map (f ≫ g ≫ h).1 :=
  congrArg (fun k : p ⟶ s => (F.right p.1).map k.2 ≫ (F.left s.2).map k.1)
    (Bicategory.Strict.assoc f g h)

omit [Bicategory.Strict C] in
/-- The source associator maps to the complete equality transport above. -/
theorem productMap₂_associator_eqToHom {p q r s : A × B}
    (f : p ⟶ q) (g : q ⟶ r) (h : r ⟶ s) :
    F.productMap₂ (α_ f g h).hom =
      eqToHom (F.axisMap_associativity_eq f.1 g.1 h.1 f.2 g.2 h.2) := by
  rw [Bicategory.Strict.associator_eqToIso]
  change F.productPrelax.map₂ (eqToHom (Bicategory.Strict.assoc f g h)) = _
  rw [PrelaxFunctor.map₂_eqToHom]
  with_unfolding_all rfl

/-- The complete associativity square of the product comparison. -/
theorem productMapComp_associativity {p q r s : A × B}
    (f : p ⟶ q) (g : q ⟶ r) (h : r ⟶ s) (hF : IsCubical F) :
    (F.productMapComp (f ≫ g) h).hom ≫
        (F.productMapComp f g).hom ▷ F.productMap h ≫
          (α_ (F.productMap f) (F.productMap g) (F.productMap h)).hom =
      F.productMap₂ (α_ f g h).hom ≫ (F.productMapComp f (g ≫ h)).hom ≫
        F.productMap f ◁ (F.productMapComp g h).hom := by
  rw [F.productMap₂_associator_eqToHom f g h]
  have hRectangle := rectangleComparison_associativity
    (StrictFunctor.map_comp (F.right p.1) f.2 g.2)
    (StrictFunctor.map_comp (F.left r.2) f.1 g.1)
    (StrictFunctor.map_comp (F.left s.2) f.1 g.1)
    (StrictFunctor.map_comp (F.right p.1) g.2 h.2)
    (StrictFunctor.map_comp (F.right q.1) g.2 h.2)
    (StrictFunctor.map_comp (F.left s.2) g.1 h.1)
    (StrictFunctor.map_comp (F.right p.1) (f.2 ≫ g.2) h.2)
    (StrictFunctor.map_comp (F.left s.2) (f.1 ≫ g.1) h.1)
    (StrictFunctor.map_comp (F.right p.1) f.2 (g.2 ≫ h.2))
    (StrictFunctor.map_comp (F.left s.2) f.1 (g.1 ≫ h.1))
    (F.γ f.1 g.2) (F.γ f.1 h.2) (F.γ g.1 h.2)
    (F.γ (f.1 ≫ g.1) h.2) (F.γ f.1 (g.2 ≫ h.2))
    (F.gamma_comp_left_expansion f.1 g.1 h.2 hF)
    (F.gamma_comp_right_expansion f.1 g.2 h.2 hF)
    (F.axisMap_associativity_eq f.1 g.1 h.1 f.2 g.2 h.2)
  simpa only [productMap, productMapComp, axisMapCompIso, rectangleComparison,
    Bicategory.Prod.comp_fst, Bicategory.Prod.comp_snd, Category.assoc] using hRectangle

end CategoryTheory.Gray.CubicalData
