/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomologyCoalgebra.ZeroDifferentialPrimitives
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import Mathlib.Tactic.Abel

/-!
# Skew-primitive equations for two chosen points

The two points enter different tensor factors. Setting them equal recovers the
existing categorical primitive equation. Comonoid morphisms preserving the
points intertwine the equations, and the difference of two group-like points
is annihilated by the corresponding equation.
-/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory
open scoped ComonObj

universe u v

namespace CategoryTheory.ComonObj.SkewPrimitives

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  {A B : C}

/-- Insert a chosen point into the right factor. -/
def rightInsertion (h : 𝟙_ C ⟶ A) : A ⟶ A ⊗ A :=
  (ρ_ A).inv ≫ (𝟙 A ⊗ₘ h)

/-- Insert a chosen point into the left factor. -/
def leftInsertion (g : 𝟙_ C ⟶ A) : A ⟶ A ⊗ A :=
  (λ_ A).inv ≫ (g ⊗ₘ 𝟙 A)

/-- The `(g,h)`-skew-primitive equation, with `g` in the left factor. -/
def equation [ComonObj A] (g h : 𝟙_ C ⟶ A) : A ⟶ A ⊗ A :=
  Δ[A] - (rightInsertion h + leftInsertion g)

/-- The equal-point case is the retained canonical primitive equation. -/
theorem equation_self [ComonObj A] (g : 𝟙_ C ⟶ A) :
    equation g g = ComonObj.primitiveEquation A g := rfl

/-- A morphism satisfies the skew-primitive equation precisely when its
coproduct is the sum of the two prescribed insertion terms. -/
theorem condition_iff [ComonObj A] {X : C} (g h : 𝟙_ C ⟶ A) (a : X ⟶ A) :
    a ≫ equation g h = 0 ↔
      a ≫ Δ[A] = a ≫ rightInsertion h + a ≫ leftInsertion g := by
  simp only [equation, Preadditive.comp_sub, Preadditive.comp_add, sub_eq_zero]

/-- Right insertion commutes with a map carrying the chosen right point. -/
@[reassoc]
theorem rightInsertion_naturality (h : 𝟙_ C ⟶ A) (h' : 𝟙_ C ⟶ B)
    (f : A ⟶ B) (hh : h ≫ f = h') :
    rightInsertion h ≫ (f ⊗ₘ f) = f ≫ rightInsertion h' := by
  rw [rightInsertion, rightInsertion, tensorHom_comp_tensorHom,
    Category.id_comp, hh, tensorHom_def,
    ← rightUnitor_inv_naturality_assoc, id_tensorHom]

/-- Left insertion commutes with a map carrying the chosen left point. -/
@[reassoc]
theorem leftInsertion_naturality (g : 𝟙_ C ⟶ A) (g' : 𝟙_ C ⟶ B)
    (f : A ⟶ B) (hg : g ≫ f = g') :
    leftInsertion g ≫ (f ⊗ₘ f) = f ≫ leftInsertion g' := by
  rw [leftInsertion, leftInsertion, tensorHom_comp_tensorHom,
    Category.id_comp, hg, tensorHom_def',
    ← leftUnitor_inv_naturality_assoc, tensorHom_id]

/-- A point-preserving comonoid morphism intertwines the skew equations. -/
@[reassoc]
theorem equation_naturality [ComonObj A] [ComonObj B]
    (g h : 𝟙_ C ⟶ A) (g' h' : 𝟙_ C ⟶ B) (f : A ⟶ B)
    [IsComonHom f] (hg : g ≫ f = g') (hh : h ≫ f = h') :
    equation g h ≫ (f ⊗ₘ f) = f ≫ equation g' h' := by
  simp only [equation, Preadditive.sub_comp, Preadditive.add_comp,
    Preadditive.comp_sub, Preadditive.comp_add, Category.assoc]
  rw [IsComonHom.hom_comul, rightInsertion_naturality h h' f hh,
    leftInsertion_naturality g g' f hg]

/-- Evaluate right insertion on a point using the unit coproduct coordinate. -/
theorem point_rightInsertion (a h : 𝟙_ C ⟶ A) :
    a ≫ rightInsertion h = (λ_ (𝟙_ C)).inv ≫ (a ⊗ₘ h) := by
  rw [rightInsertion, rightUnitor_inv_naturality_assoc, ← tensorHom_def,
    unitors_inv_equal]

/-- Evaluate left insertion on a point using the same unit coordinate. -/
theorem point_leftInsertion (a g : 𝟙_ C ⟶ A) :
    a ≫ leftInsertion g = (λ_ (𝟙_ C)).inv ≫ (g ⊗ₘ a) := by
  rw [leftInsertion, leftUnitor_inv_naturality_assoc, ← tensorHom_def']

attribute [local instance] ComonObj.instTensorUnit

/-- The actual difference of two group-like points is skew-primitive. -/
theorem difference_condition [ComonObj A] (g h : 𝟙_ C ⟶ A)
    [IsComonHom g] [IsComonHom h] : (g - h) ≫ equation g h = 0 := by
  apply (condition_iff g h (g - h)).mpr
  rw [Preadditive.sub_comp, IsComonHom.hom_comul, IsComonHom.hom_comul]
  simp only [Preadditive.sub_comp, point_rightInsertion, point_leftInsertion]
  change (λ_ (𝟙_ C)).inv ≫ (g ⊗ₘ g) - (λ_ (𝟙_ C)).inv ≫ (h ⊗ₘ h) =
    ((λ_ (𝟙_ C)).inv ≫ (g ⊗ₘ h) - (λ_ (𝟙_ C)).inv ≫ (h ⊗ₘ h)) +
      ((λ_ (𝟙_ C)).inv ≫ (g ⊗ₘ g) - (λ_ (𝟙_ C)).inv ≫ (g ⊗ₘ h))
  abel

/-- The same difference has zero counit. -/
theorem difference_counit [ComonObj A] (g h : 𝟙_ C ⟶ A)
    [IsComonHom g] [IsComonHom h] : (g - h) ≫ ε[A] = 0 := by
  simp [Preadditive.sub_comp]

end CategoryTheory.ComonObj.SkewPrimitives
