/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Differential.Cartesian
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Tactic.NormNum

/-!
# Consumers of cartesian differential categories

The seven laws are exercised as morphism equations with arbitrary parameter objects.
The zero operator satisfies CD1, CD2 and CD4–CD7, but fails CD3 on integer modules.
This separates the full interface from tangent-functor laws alone.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory CartesianDifferentialCategory

universe v u

namespace CartesianDifferentialTest

section General

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [LeftAdditive C]
  [CartesianLeftAdditive C] [CartesianDifferentialCategory C] {T X Y Z : C}

example (f g : X ⟶ Y) : differential (f + g) = differential f + differential g :=
  differential_add f g

example : differential (0 : X ⟶ Y) = 0 := differential_zero X Y

example (f : X ⟶ Y) (a b x : T ⟶ X) :
    lift (a + b) x ≫ differential f =
      lift a x ≫ differential f + lift b x ≫ differential f := direction_add f a b x

example (f : X ⟶ Y) (x : T ⟶ X) : lift (0 : T ⟶ X) x ≫ differential f = 0 :=
  direction_zero f x

example : differential (𝟙 X) = fst X X := differential_id X
example : differential (fst X Y) = fst (X ⊗ Y) (X ⊗ Y) ≫ fst X Y :=
  differential_fst X Y
example : differential (snd X Y) = fst (X ⊗ Y) (X ⊗ Y) ≫ snd X Y :=
  differential_snd X Y

example (f : T ⟶ X) (g : T ⟶ Y) :
    differential (lift f g) = lift (differential f) (differential g) :=
  differential_lift f g

example (f : X ⟶ Y) (g : Y ⟶ Z) :
    differential (f ≫ g) = lift (differential f) (snd X X ≫ f) ≫ differential g :=
  differential_comp f g

example (f : X ⟶ Y) (a b x : T ⟶ X) :
    lift (lift a (0 : T ⟶ X)) (lift b x) ≫ differential (differential f) =
      lift a x ≫ differential f := direction_linear f a b x

example (f : X ⟶ Y) (a b x : T ⟶ X) :
    lift (lift (0 : T ⟶ X) a) (lift b x) ≫ differential (differential f) =
      lift (lift (0 : T ⟶ X) b) (lift a x) ≫ differential (differential f) :=
  direction_symm f a b x

example (f : X ⟶ Y) (n : ℕ) : differential (n • f) = n • differential f :=
  differential_nsmul f n

example (f g : X ⟶ Y) : differentialHom X Y (f + g) =
    differentialHom X Y f + differentialHom X Y g := (differentialHom X Y).map_add f g

example (f : X ⟶ Y) (a x : T ⟶ X) (n : ℕ) :
    atPoint f x (n • a) = n • atPoint f x a := (atPoint f x).map_nsmul n a

example (f : X ⟶ Y) (g : Y ⟶ Z) (a x : T ⟶ X) :
    lift a x ≫ differential (f ≫ g) =
      lift (lift a x ≫ differential f) (x ≫ f) ≫ differential g :=
  chain_rule f g a x

example (f : X ⟶ Y) (g : Y ⟶ Z) : differential (f ⊗ₘ g) =
    lift (lift (fst (X ⊗ Y) (X ⊗ Y) ≫ fst X Y)
        (snd (X ⊗ Y) (X ⊗ Y) ≫ fst X Y) ≫ differential f)
      (lift (fst (X ⊗ Y) (X ⊗ Y) ≫ snd X Y)
        (snd (X ⊗ Y) (X ⊗ Y) ≫ snd X Y) ≫ differential g) := differential_tensor f g

example (f : X ⟶ Y) (a b c x : T ⟶ X) :
    lift (lift a b) (lift c x) ≫ differential (differential f) =
      lift a x ≫ differential f +
        lift (lift (0 : T ⟶ X) b) (lift c x) ≫ differential (differential f) :=
  second_differential_split f a b c x

example (f : X ⟶ Y) : (tangentFunctor C).map f ≫ fst Y Y = differential f :=
  tangentFunctor_map_fst f

example (f : X ⟶ Y) : (tangentFunctor C).map f ≫ snd Y Y = snd X X ≫ f :=
  tangentFunctor_map_snd f

example (f : X ⟶ Y) (g : Y ⟶ Z) :
    (tangentFunctor C).map (f ≫ g) = (tangentFunctor C).map f ≫ (tangentFunctor C).map g :=
  (tangentFunctor C).map_comp f g

example (f : X ⟶ Y) :
    (tangentFunctor C).map f ≫ (tangentProjection C).app Y =
      (tangentProjection C).app X ≫ f := (tangentProjection C).naturality f

example (f : X ⟶ Y) :
    f ≫ (tangentZero C).app Y = (tangentZero C).app X ≫ (tangentFunctor C).map f :=
  (tangentZero C).naturality f

example : tangentZero C ≫ tangentProjection C = 𝟙 (𝟭 C) := tangentZero_projection

end General

section MissingAxiom

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [LeftAdditive C]
  [CartesianLeftAdditive C] {T X Y Z : C}

private def zeroOperator {X Y : C} (_f : X ⟶ Y) : X ⊗ X ⟶ Y := 0

-- CD1.
example (f g : X ⟶ Y) : zeroOperator (f + g) = zeroOperator f + zeroOperator g := by
  simp [zeroOperator]
example : zeroOperator (0 : X ⟶ Y) = 0 := rfl

-- CD2.
example (f : X ⟶ Y) (a b x : T ⟶ X) :
    lift (a + b) x ≫ zeroOperator f =
      lift a x ≫ zeroOperator f + lift b x ≫ zeroOperator f := by simp [zeroOperator]
example (f : X ⟶ Y) (x : T ⟶ X) : lift (0 : T ⟶ X) x ≫ zeroOperator f = 0 := by
  simp [zeroOperator]

-- CD4 and CD5.
example (f : T ⟶ X) (g : T ⟶ Y) :
    zeroOperator (lift f g) = lift (zeroOperator f) (zeroOperator g) := by
  simp [zeroOperator, CartesianLeftAdditive.lift_zero]
example (f : X ⟶ Y) (g : Y ⟶ Z) :
    zeroOperator (f ≫ g) = lift (zeroOperator f) (snd X X ≫ f) ≫ zeroOperator g := by
  simp [zeroOperator]

-- CD6 and CD7, including the actual second application of this operator.
example (f : X ⟶ Y) (a b x : T ⟶ X) :
    lift (lift a (0 : T ⟶ X)) (lift b x) ≫ zeroOperator (zeroOperator f) =
      lift a x ≫ zeroOperator f := by simp [zeroOperator]
example (f : X ⟶ Y) (a b x : T ⟶ X) :
    lift (lift (0 : T ⟶ X) a) (lift b x) ≫ zeroOperator (zeroOperator f) =
      lift (lift (0 : T ⟶ X) b) (lift a x) ≫ zeroOperator (zeroOperator f) := by
  simp [zeroOperator]

end MissingAxiom

noncomputable section

local instance : CartesianMonoidalCategory (ModuleCat ℤ) :=
  CartesianMonoidalCategory.ofHasFiniteProducts

local instance : CartesianDifferentialCategory (ModuleCat ℤ) :=
  ofAllAdditive (fun _ ↦ ⟨fun _ _ ↦ Preadditive.add_comp _ _ _ _ _ _, Limits.zero_comp⟩)

private def integers : ModuleCat ℤ := ModuleCat.of ℤ ℤ

example : zeroOperator (𝟙 integers) ≠ fst integers integers := by
  intro h
  have h' := congrArg (fun f ↦ lift (𝟙 integers) (0 : integers ⟶ integers) ≫ f) h
  have hid : (0 : integers ⟶ integers) = 𝟙 integers := by
    simpa [zeroOperator] using h'
  have hvalue := congrArg (fun f : integers ⟶ integers ↦ f.hom (1 : ℤ)) hid
  change (0 : ℤ) = 1 at hvalue
  norm_num at hvalue

-- This is a genuine differential-category structure, with different base and direction maps.
example : atPoint (𝟙 integers) (7 • (𝟙 integers)) (2 • (𝟙 integers)) =
    2 • (𝟙 integers) := by
  change lift _ _ ≫ differential (𝟙 integers) = _
  simp

example : ((tangentProjection (ModuleCat ℤ)).app integers) = snd integers integers := rfl

example : ((tangentZero (ModuleCat ℤ)).app integers) ≫
    (tangentProjection (ModuleCat ℤ)).app integers = 𝟙 integers := by
  exact lift_snd _ _

end

end CartesianDifferentialTest
