/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Monoidal.Closed.Cartesian

/-!
# Global elements and unit-shaped mapping objects

Use Mathlib's `curryHomEquiv'` for global elements. A chosen isomorphism
`P ≅ 𝟙_ C` gives coordinates on `P`-elements without a braiding or global
closedness assumption. The Cartesian specialization identifies the inverse
of the unit-shaped exponential comparison with the curry of the second projection.
-/

@[expose] public section

namespace CategoryTheory.MonoidalClosed

open Category MonoidalCategory

universe v u

section

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- For closed `A`, uncurrying a global element after postcomposition by `[A, f]`
is ordinary postcomposition by `f`. -/
@[reassoc]
theorem uncurry'_map {A X Y : C} [Closed A] (f : X ⟶ Y)
    (p : 𝟙_ C ⟶ (ihom A).obj X) :
    uncurry' (p ≫ (ihom A).map f) = uncurry' p ≫ f := by
  simp only [uncurry', uncurry_natural_right, Category.assoc]

/-- For closed `A` and `B`, uncurrying a global element after internal precomposition
by `a : A ⟶ B` is ordinary precomposition by `a`. -/
@[reassoc]
theorem uncurry'_pre {A B X : C} [Closed A] [Closed B] (a : A ⟶ B)
    (p : 𝟙_ C ⟶ (ihom B).obj X) :
    uncurry' (p ≫ (pre a).app X) = a ≫ uncurry' p := by
  simp only [uncurry', uncurry_pre_app]
  rw [← Category.assoc, ← rightUnitor_inv_naturality, Category.assoc]

/-- For closed `A` and `B`, the global element of `a ≫ f` is the global element of
`f` followed by internal precomposition by `a`. -/
@[reassoc]
theorem curry'_pre {A B X : C} [Closed A] [Closed B] (a : A ⟶ B) (f : B ⟶ X) :
    curry' (a ≫ f) = curry' f ≫ (pre a).app X := by
  apply uncurry'_injective
  rw [uncurry'_pre, uncurry'_curry', uncurry'_curry']

/-- For closed `A` and `e : P ≅ 𝟙_ C`, the bijection from maps `A ⟶ X` to
`P`-elements of `[A, X]`. It sends `f` to `e.hom ≫ curry' f`, and its inverse
sends `p` to `uncurry' (e.inv ≫ p)`. -/
@[simps! apply symm_apply]
def pointedHomEquiv (A X : C) [Closed A] {P : C} (e : P ≅ 𝟙_ C) :
    (A ⟶ X) ≃ (P ⟶ (ihom A).obj X) :=
  curryHomEquiv'.trans (e.symm.homCongr (Iso.refl _))

/-- For closed `A`, the point corresponding to its identity is
`e.hom ≫ MonoidalClosed.id A`. -/
theorem pointedHomEquiv_id (A : C) [Closed A] {P : C} (e : P ≅ 𝟙_ C) :
    pointedHomEquiv A A e (𝟙 A) = e.hom ≫ MonoidalClosed.id A := by
  simp [pointedHomEquiv, Iso.homCongr]

/-- For a closed `P`, the natural comparison `[P, -] ≅ 𝟭 C` associated with
`e : P ≅ 𝟙_ C`. It is the adjunction mate of
`(tensoringLeft C).mapIso e ≪≫ leftUnitorNatIso C : tensorLeft P ≅ 𝟭 C`;
its inverse component at `X` is the curry of `e.hom ▷ X ≫ (λ_ X).hom`.
No closed structure on the tensor unit is required. -/
def pointedIhomIso {P : C} [Closed P] (e : P ≅ 𝟙_ C) : ihom P ≅ 𝟭 C :=
  (conjugateIsoEquiv (Adjunction.id (C := C)) (ihom.adjunction P)
    ((tensoringLeft C).mapIso e ≪≫ leftUnitorNatIso C)).symm

/-- With only `P` closed, the inverse of the comparison `[P, X] ≅ X`
uncurries to `e.hom ▷ X ≫ (λ_ X).hom`. -/
theorem pointedIhomIso_inv_uncurry {P : C} [Closed P] (e : P ≅ 𝟙_ C) (X : C) :
    uncurry ((pointedIhomIso e).inv.app X) = e.hom ▷ X ≫ (λ_ X).hom := by
  have h := conjugateEquiv_counit (Adjunction.id (C := C)) (ihom.adjunction P)
    ((tensoringLeft C).mapIso e ≪≫ leftUnitorNatIso C).hom X
  change uncurry ((pointedIhomIso e).inv.app X) =
    (e.hom ▷ X ≫ (λ_ X).hom) ≫ 𝟙 X at h
  exact h.trans (Category.comp_id _)

end

section Cartesian

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

/-- In a Cartesian monoidal category, for closed `P` and
`e : P ≅ 𝟙_ C`, the inverse component `X ⟶ [P, X]` is the curry of
`snd P X : P ⊗ X ⟶ X`. -/
theorem pointedIhomIso_inv_eq_curry_snd
    {P : C} [Closed P] (e : P ≅ 𝟙_ C) (X : C) :
    (pointedIhomIso e).inv.app X = curry (CartesianMonoidalCategory.snd P X) := by
  apply uncurry_injective
  rw [pointedIhomIso_inv_uncurry, uncurry_curry]
  have he : e.hom = CartesianMonoidalCategory.toUnit P :=
    CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _
  rw [he, CartesianMonoidalCategory.whiskerRight_toUnit_comp_leftUnitor_hom]

end Cartesian

end CategoryTheory.MonoidalClosed
