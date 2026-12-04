/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Differential.Cartesian

/-!
# Linear morphisms in a cartesian differential category

A morphism `f : X ⟶ Y` is linear if `Df = fst X X ≫ f`, in direction-first order.
Linear maps are additive, and identities, zero maps and projections are linear.
Linearity is closed under composition, sums, pairing, products and inversion of isomorphisms.
The tangent map of a linear map is its ordinary product with itself.

## References

* R. F. Blute, J. R. B. Cockett and R. A. G. Seely, *Cartesian differential categories*,
  Theory and Applications of Categories 22 (2009), no. 23, 622–672,
  Definition 2.2.1 and Lemma 2.2.2.
-/

@[expose] public section

universe v u

namespace CategoryTheory

open MonoidalCategory CartesianMonoidalCategory CartesianDifferentialCategory

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [LeftAdditive C]
  [CartesianLeftAdditive C] [CartesianDifferentialCategory C]

/-- A morphism in a cartesian differential category is linear when its differential ignores
the base point and applies the morphism to the direction: `Df = fst X X ≫ f`. -/
def IsLinear : MorphismProperty C := fun {X _} f ↦ differential f = fst X X ≫ f

namespace IsLinear

variable {W X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z}

/-- Every identity is linear. -/
lemma id (X : C) : IsLinear (𝟙 X) := by simp [IsLinear]

/-- Every zero map is linear. -/
lemma zero (X Y : C) : IsLinear (0 : X ⟶ Y) := by simp [IsLinear]

/-- The first product projection is linear. -/
lemma fst (X Y : C) : IsLinear (CartesianMonoidalCategory.fst X Y) :=
  differential_fst X Y

/-- The second product projection is linear. -/
lemma snd (X Y : C) : IsLinear (CartesianMonoidalCategory.snd X Y) :=
  differential_snd X Y

/-- A linear morphism preserves all parameterized sums and zero maps, so is additive.
No cancellation or additive inverses are required. -/
lemma isAdditive (hf : IsLinear f) : IsAdditive f := by
  have hf' : differential f = CartesianMonoidalCategory.fst X X ≫ f := hf
  constructor
  · intro T a b
    have h := direction_add f a b (0 : T ⟶ X)
    simpa only [hf', ← Category.assoc, lift_fst] using h
  · intro T
    have h := direction_zero f (0 : T ⟶ X)
    simpa only [hf', ← Category.assoc, lift_fst] using h

/-- Composites of linear maps are linear, in the order `f ≫ g`. -/
lemma comp (hf : IsLinear f) (hg : IsLinear g) : IsLinear (f ≫ g) := by
  change differential (f ≫ g) = CartesianMonoidalCategory.fst X X ≫ f ≫ g
  rw [differential_comp, hg, ← Category.assoc, lift_fst, hf, Category.assoc]

/-- Sums of linear maps are linear. -/
lemma add {g : X ⟶ Y} (hf : IsLinear f) (hg : IsLinear g) : IsLinear (f + g) := by
  change differential (f + g) = CartesianMonoidalCategory.fst X X ≫ (f + g)
  rw [differential_add, hf, hg, LeftAdditive.comp_add]

/-- Natural-number multiples of a linear map are linear. -/
lemma nsmul (hf : IsLinear f) (n : ℕ) : IsLinear (n • f) := by
  change differential (n • f) = CartesianMonoidalCategory.fst X X ≫ (n • f)
  rw [differential_nsmul, hf, LeftAdditive.comp_nsmul]

/-- Pairing two linear maps is linear. -/
lemma lift {T X Y : C} {f : T ⟶ X} {g : T ⟶ Y}
    (hf : IsLinear f) (hg : IsLinear g) : IsLinear (CartesianMonoidalCategory.lift f g) := by
  change differential (CartesianMonoidalCategory.lift f g) =
    CartesianMonoidalCategory.fst T T ≫ CartesianMonoidalCategory.lift f g
  rw [differential_lift, hf, hg, comp_lift]

/-- The diagonal map is linear. -/
lemma diagonal (X : C) : IsLinear (CartesianMonoidalCategory.lift (𝟙 X) (𝟙 X)) :=
  lift (id X) (id X)

/-- Products of linear maps are linear for the chosen cartesian monoidal product. -/
lemma tensor {X Y X' Y' : C} {f : X ⟶ X'} {g : Y ⟶ Y'}
    (hf : IsLinear f) (hg : IsLinear g) : IsLinear (f ⊗ₘ g) := by
  rw [← lift_fst_comp_snd_comp]
  exact lift ((fst X Y).comp hf) ((snd X Y).comp hg)

/-- The chosen object addition `fst + snd` is linear. -/
lemma addition (X : C) : IsLinear (CartesianLeftAdditive.addMonObj X).add :=
  (fst X X).add (snd X X)

/-- The differential of a linear morphism is linear as a map on the whole product. -/
lemma differential (hf : IsLinear f) : IsLinear (CartesianDifferentialCategory.differential f) := by
  rw [hf]
  exact (fst X X).comp hf

/-- At any parameterized base point, the differential of a linear map sends `a` to `a ≫ f`. -/
lemma atPoint (hf : IsLinear f) (a x : W ⟶ X) :
    CartesianDifferentialCategory.atPoint f x a = a ≫ f := by
  change CartesianMonoidalCategory.lift a x ≫
    CartesianDifferentialCategory.differential f = a ≫ f
  rw [hf, ← Category.assoc, lift_fst]

/-- The tangent map of a linear morphism is exactly its product with itself. -/
lemma tangent_map (hf : IsLinear f) : (tangentFunctor C).map f = f ⊗ₘ f := by
  change CartesianMonoidalCategory.lift
    (CartesianDifferentialCategory.differential f)
    (CartesianMonoidalCategory.snd X X ≫ f) = f ⊗ₘ f
  rw [hf, lift_fst_comp_snd_comp]

/-- If an isomorphism is linear in the forward direction, its inverse is linear as well. -/
lemma inv (hf : IsLinear f) [IsIso f] : IsLinear (CategoryTheory.inv f) := by
  have hchain : (tangentFunctor C).map f ≫
      CartesianDifferentialCategory.differential (CategoryTheory.inv f) =
      CartesianMonoidalCategory.fst X X := by
    have h := differential_comp f (CategoryTheory.inv f)
    rw [IsIso.hom_inv_id, differential_id] at h
    exact h.symm
  have hright : (tangentFunctor C).map f ≫
      (CartesianMonoidalCategory.fst Y Y ≫ CategoryTheory.inv f) =
      CartesianMonoidalCategory.fst X X := by
    rw [← Category.assoc, tangentFunctor_map_fst, hf, Category.assoc]
    simp
  exact (cancel_epi ((tangentFunctor C).map f)).1 (hchain.trans hright.symm)

/-- Linear morphisms form a multiplicative morphism property, containing identities and
closed under composition. -/
instance : (IsLinear (C := C)).IsMultiplicative where
  id_mem := id
  comp_mem _ _ hf hg := hf.comp hg

end IsLinear

end CategoryTheory
