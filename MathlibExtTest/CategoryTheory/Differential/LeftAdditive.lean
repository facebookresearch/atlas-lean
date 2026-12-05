/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Differential.LeftAdditive
import Mathlib.CategoryTheory.InducedCategory
import Mathlib.CategoryTheory.Types.Basic
import Mathlib.Tactic.NormNum

/-!
# Consumers of left-additive categories

The parameter-object and hom universes are independent. A concrete one-object induced category
of all functions `ℕ → ℕ` has pointwise hom addition but neither additive inverses nor additive
postcomposition by the square map. Thus the interface is not a disguised preadditive category.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

universe v u

namespace LeftAdditiveTest

section General

variable {C : Type u} [Category.{v} C] [LeftAdditive C] {T X Y Z : C}

example (f : X ⟶ Y) (g h : Y ⟶ Z) :
    LeftAdditive.precompose Z f (g + h) = f ≫ g + f ≫ h :=
  (LeftAdditive.precompose Z f).map_add g h

example (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ) :
    f ≫ (n • g) = n • (f ≫ g) := LeftAdditive.comp_nsmul f g n

example (f : X ⟶ Y) (hf : IsAdditive f) (a b : T ⟶ X) :
    IsAdditive.postcompose hf T (a + b) = a ≫ f + b ≫ f := hf.add_comp a b

example (f : X ⟶ Y) (hf : IsAdditive f) : (0 : T ⟶ X) ≫ f = 0 := hf.zero_comp

example (f : X ⟶ Y) (hf : IsAdditive f) (a : T ⟶ X) (n : ℕ) :
    (n • a) ≫ f = n • (a ≫ f) := hf.nsmul_comp a n

example (f g : X ⟶ Y) (h : Y ⟶ Z) (hf : IsAdditive f) (hg : IsAdditive g)
    (hh : IsAdditive h) : IsAdditive ((f + g) ≫ h) := (hf.add hg).comp hh

example : IsAdditive (0 : X ⟶ Y) := IsAdditive.zero X Y

example : (IsAdditive (C := C)).IsMultiplicative := inferInstance

end General

section ProductsWithoutAdditiveProjections

variable {C : Type u} [Category.{v} C] [LeftAdditive C] [CartesianMonoidalCategory C]
  {T X : C}

example : AddMonObj X := CartesianLeftAdditive.addMonObj X

example (a b : T ⟶ X) : lift a b ≫ (CartesianLeftAdditive.addMonObj X).add = a + b :=
  CartesianLeftAdditive.lift_addition a b

end ProductsWithoutAdditiveProjections

section Cartesian

variable {C : Type u} [Category.{v} C] [LeftAdditive C] [CartesianMonoidalCategory C]
  [CartesianLeftAdditive C] {T X Y Z : C}

example (a b : T ⟶ X) (c d : T ⟶ Y) :
    lift a c + lift b d = lift (a + b) (c + d) :=
  CartesianLeftAdditive.lift_add a b c d

example : lift (0 : T ⟶ X) (0 : T ⟶ Y) = 0 :=
  CartesianLeftAdditive.lift_zero T X Y

example (f : T ⟶ X) (g : T ⟶ Y) (hf : IsAdditive f) (hg : IsAdditive g) :
    IsAdditive (lift f g) := CartesianLeftAdditive.additive_lift hf hg

example : IsAdditive (lift (𝟙 X) (𝟙 X)) := CartesianLeftAdditive.additive_diagonal X

example (f : X ⟶ Y) (g : Y ⟶ Z) (hf : IsAdditive f) (hg : IsAdditive g) :
    IsAdditive (f ⊗ₘ g) := CartesianLeftAdditive.additive_tensor hf hg

example (a b : T ⟶ X) :
    lift a b ≫ (CartesianLeftAdditive.addMonObj X).add = a + b :=
  CartesianLeftAdditive.lift_addition a b

example : IsAdditive (CartesianLeftAdditive.addMonObj X).add :=
  CartesianLeftAdditive.additive_addition X

example (f : X ⟶ Y) (hf : IsAdditive f) :
    letI := CartesianLeftAdditive.addMonObj X
    letI := CartesianLeftAdditive.addMonObj Y
    IsAddMonHom f := CartesianLeftAdditive.isAddMonHom_of_additive hf

example (f : X ⟶ Y) :
    IsAdditive f ↔ (letI := CartesianLeftAdditive.addMonObj X;
      letI := CartesianLeftAdditive.addMonObj Y; IsAddMonHom f) :=
  CartesianLeftAdditive.additive_iff_isAddMonHom f

example : (CartesianLeftAdditive.addMonObj (X ⊗ Y)).add =
    lift ((fst (X ⊗ Y) (X ⊗ Y) ≫ fst X Y) + (snd (X ⊗ Y) (X ⊗ Y) ≫ fst X Y))
      ((fst (X ⊗ Y) (X ⊗ Y) ≫ snd X Y) + (snd (X ⊗ Y) (X ⊗ Y) ≫ snd X Y)) :=
  CartesianLeftAdditive.product_addition X Y

example [BraidedCategory C] :
    letI := CartesianLeftAdditive.addMonObj X
    IsCommAddMonObj X := CartesianLeftAdditive.isCommAddMonObj X

example : (CartesianLeftAdditive.addMonObj (X ⊗ Y)).zero =
    lift (CartesianLeftAdditive.addMonObj X).zero (CartesianLeftAdditive.addMonObj Y).zero :=
  CartesianLeftAdditive.product_zero X Y

end Cartesian

section Preadditive

variable {C : Type u} [Category.{v} C] [Preadditive C] [CartesianMonoidalCategory C]

example : LeftAdditive C := inferInstance
example : CartesianLeftAdditive C := inferInstance

end Preadditive

private abbrev NatFunctions := InducedCategory (Type) (fun _ : PUnit ↦ ℕ)

private def functionEquiv {X Y : NatFunctions} : (X ⟶ Y) ≃ (ℕ → ℕ) :=
  InducedCategory.homEquiv.trans TypeCat.homEquiv

private instance : LeftAdditive NatFunctions where
  homMonoid _ _ := functionEquiv.addCommMonoid
  comp_add f g h := by
    apply functionEquiv.injective
    funext n
    rfl
  comp_zero f := by
    apply functionEquiv.injective
    funext n
    rfl

private def point : NatFunctions := PUnit.unit
private def ofFunction (f : ℕ → ℕ) : point ⟶ point :=
  InducedCategory.homMk (TypeCat.ofHom f)
private def square : point ⟶ point := ofFunction (fun n ↦ n * n)
private def translation : point ⟶ point := ofFunction (fun n ↦ n + 1)
private def one : point ⟶ point := ofFunction (fun _ ↦ 1)

example : functionEquiv (square ≫ translation) 2 = 5 := rfl
example : functionEquiv (translation ≫ square) 2 = 9 := rfl

example : square ≫ (one + one) = square ≫ one + square ≫ one :=
  LeftAdditive.comp_add _ _ _

example : ¬ IsAdditive square := by
  intro h
  have h' := congrArg (fun f : point ⟶ point ↦ functionEquiv f 0) (h.add_comp one one)
  change (1 + 1) * (1 + 1) = 1 * 1 + 1 * 1 at h'
  norm_num at h'

example : ¬ IsAdditive translation := by
  intro h
  have h' := congrArg (fun f : point ⟶ point ↦ functionEquiv f 0)
    (h.zero_comp (W := point))
  change 0 + 1 = 0 at h'
  norm_num at h'

example : ¬ ∃ f : point ⟶ point, one + f = 0 := by
  rintro ⟨f, h⟩
  have h' := congrArg (fun g : point ⟶ point ↦ functionEquiv g 0) h
  change 1 + functionEquiv f 0 = 0 at h'
  exact Nat.one_ne_zero ((Nat.add_eq_zero_iff.mp h').1)

example : IsAdditive (𝟙 point) := IsAdditive.id point

end LeftAdditiveTest
