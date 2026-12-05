/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Differential.Linear

/-!
# Consumers of linear morphisms

The closure laws require only a cartesian differential category, with independent hom and
object universes. These clients include the inverse of a linear isomorphism, both components
of its tangent map, and the relation to additive monoid objects.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory CartesianDifferentialCategory

universe v u

namespace LinearMorphismTest

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [LeftAdditive C]
  [CartesianLeftAdditive C] [CartesianDifferentialCategory C] {T X Y Z : C}

example : IsLinear (𝟙 X) := IsLinear.id X
example : IsLinear (0 : X ⟶ Y) := IsLinear.zero X Y
example : IsLinear (fst X Y) := IsLinear.fst X Y
example : IsLinear (snd X Y) := IsLinear.snd X Y

example (f : X ⟶ Y) (hf : IsLinear f) : IsAdditive f := hf.isAdditive

example (f : X ⟶ Y) (hf : IsLinear f) (a b : T ⟶ X) :
    (a + b) ≫ f = a ≫ f + b ≫ f := hf.isAdditive.add_comp a b

example (f : X ⟶ Y) (g : Y ⟶ Z) (hf : IsLinear f) (hg : IsLinear g) :
    IsLinear (f ≫ g) := hf.comp hg

example (f g : X ⟶ Y) (hf : IsLinear f) (hg : IsLinear g) :
    IsLinear (f + g) := hf.add hg

example (f : X ⟶ Y) (hf : IsLinear f) (n : ℕ) : IsLinear (n • f) := hf.nsmul n

example (f : T ⟶ X) (g : T ⟶ Y) (hf : IsLinear f) (hg : IsLinear g) :
    IsLinear (lift f g) := hf.lift hg

example : IsLinear (lift (𝟙 X) (𝟙 X)) := IsLinear.diagonal X

example (f : X ⟶ Y) (g : Y ⟶ Z) (hf : IsLinear f) (hg : IsLinear g) :
    IsLinear (f ⊗ₘ g) := hf.tensor hg

example : IsLinear (CartesianLeftAdditive.addMonObj X).add := IsLinear.addition X

example (f : X ⟶ Y) (hf : IsLinear f) : IsLinear (differential f) := hf.differential

example (f : X ⟶ Y) (hf : IsLinear f) (a x : T ⟶ X) :
    atPoint f x a = a ≫ f := hf.atPoint a x

example (f : X ⟶ Y) (hf : IsLinear f) : (tangentFunctor C).map f = f ⊗ₘ f :=
  hf.tangent_map

example (f : X ⟶ Y) (hf : IsLinear f) [IsIso f] : IsLinear (inv f) := hf.inv

example (e : X ≅ Y) (he : IsLinear e.hom) : IsLinear e.inv := by
  simpa using he.inv

example (f : X ⟶ Y) (hf : IsLinear f) :
    (tangentFunctor C).map f ≫ fst Y Y = fst X X ≫ f := by
  rw [hf.tangent_map, tensorHom_fst]

example (f : X ⟶ Y) (hf : IsLinear f) :
    (tangentFunctor C).map f ≫ snd Y Y = snd X X ≫ f := by
  rw [hf.tangent_map, tensorHom_snd]

example (f : X ⟶ Y) (hf : IsLinear f) :
    letI := CartesianLeftAdditive.addMonObj X
    letI := CartesianLeftAdditive.addMonObj Y
    IsAddMonHom f := CartesianLeftAdditive.isAddMonHom_of_additive hf.isAdditive

example : (IsLinear (C := C)).IsMultiplicative := inferInstance

#print axioms CategoryTheory.IsLinear.isAdditive
#print axioms CategoryTheory.IsLinear.inv
#print axioms CategoryTheory.CartesianDifferentialCategory.tangentZero_projection

end LinearMorphismTest
