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

public import Mathlib.CategoryTheory.Functor.Const
public import Mathlib.CategoryTheory.Functor.Currying

/-!
# Powers of a binary functor with a chosen starting object

For a category `C`, a binary functor `F : C × C ⥤ C`, and an object `U`, define the
left-associated powers by `P₀(X) = U` and `Pₙ₊₁(X) = F(Pₙ(X), X)`. The power maps
come from products and composition of functors. No unit or associativity structure on `F`
is required. A monoidal tensor functor specializes this construction by taking `U` to its
unit; an induced cochain bifunctor specializes it before monoidal coherence is available.
-/

@[expose] public section

set_option autoImplicit false

universe v u

namespace CategoryTheory.Functor.BinaryPower

open scoped CategoryTheory.Prod

variable {C : Type u} [Category.{v} C]

/-- Left-associated powers of a binary functor, beginning at the chosen object `U`. -/
noncomputable def powerFunctor (F : C × C ⥤ C) (U : C) : ℕ → C ⥤ C
  | 0 => (Functor.const C).obj U
  | n + 1 => (powerFunctor F U n).prod' (𝟭 C) ⋙ F

/-- The zeroth power is constant at the chosen starting object. -/
@[simp]
theorem powerFunctor_obj_zero (F : C × C ⥤ C) (U X : C) :
    (powerFunctor F U 0).obj X = U := rfl

/-- A successor applies the binary functor to the preceding power and the original object. -/
@[simp]
theorem powerFunctor_obj_succ (F : C × C ⥤ C) (U X : C) (n : ℕ) :
    (powerFunctor F U (n + 1)).obj X = F.obj ((powerFunctor F U n).obj X, X) := rfl

/-- The zeroth power map is the identity of the chosen starting object. -/
@[simp]
theorem powerFunctor_map_zero (F : C × C ⥤ C) (U : C) {X Y : C} (f : X ⟶ Y) :
    (powerFunctor F U 0).map f = 𝟙 U := rfl

/-- A successor applies the binary functor to the two corresponding power maps. -/
@[simp]
theorem powerFunctor_map_succ (F : C × C ⥤ C) (U : C) {X Y : C}
    (f : X ⟶ Y) (n : ℕ) :
    (powerFunctor F U (n + 1)).map f =
      F.map ((powerFunctor F U n).map f ×ₘ f) := rfl

end CategoryTheory.Functor.BinaryPower
