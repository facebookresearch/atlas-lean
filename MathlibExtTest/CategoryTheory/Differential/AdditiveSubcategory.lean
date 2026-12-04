/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Differential.AdditiveSubcategory
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Tactic.NormNum

/-!
# Consumers of the additive subcategory

Both universal properties are checked, including the literal coproduct desc formula.
The two injections into the biproduct of integer modules are distinct.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory CategoryTheory.Limits
open AdditiveSubcategory

universe v u

namespace AdditiveSubcategoryTest

section TerminalOnly

variable {C : Type u} [Category.{v} C] [LeftAdditive C] [HasTerminal C]

example : HasTerminal (AdditiveSubcategory C) := inferInstance
example : HasZeroObject (AdditiveSubcategory C) := inferInstance

end TerminalOnly

section General

variable {C : Type u} [Category.{v} C] [LeftAdditive C] [CartesianMonoidalCategory C]
  [CartesianLeftAdditive C] {T X Y Z : AdditiveSubcategory C}

example : AddCommMonoid (X ⟶ Y) := inferInstance
example : LeftAdditive (AdditiveSubcategory C) := inferInstance
example : HasZeroMorphisms (AdditiveSubcategory C) := inferInstance
example : HasZeroObject (AdditiveSubcategory C) := inferInstance
example : HasBinaryBiproducts (AdditiveSubcategory C) := inferInstance

example (f : X ⟶ Y) : (homEquiv X Y f).val = f.hom := rfl
example (f : homSubmonoid X Y) : ((homEquiv X Y).symm f).hom = f.val := rfl
example (f : X ⟶ Y) : (homEquiv X Y).symm (homEquiv X Y f) = f :=
  (homEquiv X Y).symm_apply_apply f
example (f : homSubmonoid X Y) : homEquiv X Y ((homEquiv X Y).symm f) = f :=
  (homEquiv X Y).apply_symm_apply f
example (f g : X ⟶ Y) : (f + g).hom = f.hom + g.hom := add_hom f g
example : (0 : X ⟶ Y).hom = 0 := zero_hom X Y

example (f : T ⟶ X) (g : T ⟶ Y) :
    ((binaryBiconeIsLimit X Y).lift (BinaryFan.mk f g)).hom = lift f.hom g.hom := rfl

example (f : X ⟶ Z) (g : Y ⟶ Z) :
    ((binaryBiconeIsColimit X Y).desc (BinaryCofan.mk f g)).hom =
      fst X.obj Y.obj ≫ f.hom + snd X.obj Y.obj ≫ g.hom := rfl

example (f : T ⟶ X) (g : T ⟶ Y) :
    (binaryBiconeIsLimit X Y).lift (BinaryFan.mk f g) ≫ (binaryBicone X Y).fst = f :=
  (binaryBiconeIsLimit X Y).fac (BinaryFan.mk f g) ⟨WalkingPair.left⟩

example (f : T ⟶ X) (g : T ⟶ Y) :
    (binaryBiconeIsLimit X Y).lift (BinaryFan.mk f g) ≫ (binaryBicone X Y).snd = g :=
  (binaryBiconeIsLimit X Y).fac (BinaryFan.mk f g) ⟨WalkingPair.right⟩

example (f : X ⟶ Z) (g : Y ⟶ Z) :
    (binaryBicone X Y).inl ≫ (binaryBiconeIsColimit X Y).desc (BinaryCofan.mk f g) = f :=
  (binaryBiconeIsColimit X Y).fac (BinaryCofan.mk f g) ⟨WalkingPair.left⟩

example (f : X ⟶ Z) (g : Y ⟶ Z) :
    (binaryBicone X Y).inr ≫ (binaryBiconeIsColimit X Y).desc (BinaryCofan.mk f g) = g :=
  (binaryBiconeIsColimit X Y).fac (BinaryCofan.mk f g) ⟨WalkingPair.right⟩

example : (binaryBicone X Y).IsBilimit := binaryBiconeIsBilimit X Y

end General

noncomputable section

local instance : CartesianMonoidalCategory (ModuleCat ℤ) :=
  CartesianMonoidalCategory.ofHasFiniteProducts

private def integers : AdditiveSubcategory (ModuleCat ℤ) := ⟨ModuleCat.of ℤ ℤ⟩

example : (binaryBicone integers integers).inl ≠ (binaryBicone integers integers).inr := by
  intro h
  have h' := congrArg (fun f ↦ f ≫ (binaryBicone integers integers).fst) h
  have hid : 𝟙 integers = (0 : integers ⟶ integers) := by simpa using h'
  have hvalue := congrArg (fun f : integers ⟶ integers ↦ f.hom.hom (1 : ℤ)) hid
  change (1 : ℤ) = 0 at hvalue
  norm_num at hvalue

example : (binaryBicone integers integers).inl ≫
    (binaryBiconeIsColimit integers integers).desc
      (BinaryCofan.mk (2 • (𝟙 integers)) (3 • (𝟙 integers))) = 2 • (𝟙 integers) :=
  (binaryBiconeIsColimit integers integers).fac _ ⟨WalkingPair.left⟩

example : (binaryBicone integers integers).inr ≫
    (binaryBiconeIsColimit integers integers).desc
      (BinaryCofan.mk (2 • (𝟙 integers)) (3 • (𝟙 integers))) = 3 • (𝟙 integers) :=
  (binaryBiconeIsColimit integers integers).fac _ ⟨WalkingPair.right⟩

#print axioms CategoryTheory.AdditiveSubcategory.binaryBiconeIsBilimit

end

end AdditiveSubcategoryTest
