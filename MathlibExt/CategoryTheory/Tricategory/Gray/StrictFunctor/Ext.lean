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

public import MathlibExt.CategoryTheory.Tricategory.Gray.StrictFunctor

/-! # Extensionality of strict two-functors with equal prescribed object functions -/

@[expose] public section

namespace CategoryTheory.Gray.StrictFunctor

universe uA vA wA uB vB wB

variable {A : Type uA} [Bicategory.{wA, vA} A] [Bicategory.Strict A]
  {B : Type uB} [Bicategory.{wB, vB} B] [Bicategory.Strict B]

/-- Equal prescribed object maps and equal actions in both dimensions identify the whole datum. -/
theorem hext {obj obj' : A → B} {F : Gray.StrictFunctor A B obj}
    {G : Gray.StrictFunctor A B obj'} (hObj : obj = obj')
    (hMap : ∀ {a b : A} (f : a ⟶ b), HEq (F.map f) (G.map f))
    (hMap₂ : ∀ {a b : A} {f g : a ⟶ b} (Γ : f ⟶ g), HEq (F.map₂ Γ) (G.map₂ Γ)) :
    HEq F G := by
  cases hObj
  apply heq_of_eq
  exact ext (fun f => eq_of_heq (hMap f)) hMap₂

end CategoryTheory.Gray.StrictFunctor
