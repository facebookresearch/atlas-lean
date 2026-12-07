/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author : @toskua, Avocado
-/
module

public import MathlibExt.CategoryTheory.Tricategory.Basic

/-!
# Maps of bicategory-enriched graphs

This deliberately records only an object map and pseudofunctors on hom-bicategories.
It has no unit or composition comparisons and no trihomomorphism coherence, so properties
of `GraphHom` must not be presented as properties of tricategory morphisms.
-/

@[expose] public section

namespace CategoryTheory

open Bicategory Pseudofunctor TricategoryStruct

universe x₁ w₁ v₁ u₁ x₂ w₂ v₂ u₂ x₃ w₃ v₃ u₃

namespace Tricategory

variable (S : Type u₁) [TricategoryStruct.{x₁, w₁, v₁, u₁} S]
  (T : Type u₂) [TricategoryStruct.{x₂, w₂, v₂, u₂} T]
  (U : Type u₃) [TricategoryStruct.{x₃, w₃, v₃, u₃} U]

/-- Bicategory-enriched graph map: object function and hom pseudofunctors. -/
structure GraphHom where
  /-- Action on objects. -/
  obj : S → T
  /-- Action on hom-bicategories. -/
  homPf : ∀ a b : S, (a ⟶ b) ⥤ᵖ (obj a ⟶ obj b)

namespace GraphHom

variable {S T U}

/-- Identity map of bicategory-enriched graphs. -/
@[simps]
def id : GraphHom S S where
  obj := _root_.id
  homPf a b := Pseudofunctor.id (a ⟶ b)

/-- Composition of maps of bicategory-enriched graphs. -/
@[simps]
def comp (F : GraphHom S T) (G : GraphHom T U) : GraphHom S U where
  obj := G.obj ∘ F.obj
  homPf a b := (F.homPf a b).comp (G.homPf (F.obj a) (F.obj b))

end GraphHom

end Tricategory

end CategoryTheory
