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
import MathlibExt.CategoryTheory.Tricategory.Duality.Op.Comp
import MathlibExt.CategoryTheory.Tricategory.Basic

/-!
# Tests for square-tensor transport and Op composition bridge

Arbitrary `TricategoryStruct` exercising the four transport lemmas,
the swapped compositor equation, and the two Op square-tensor exchange equations.
No terminal fixtures, no self-equalities as sole witness, no vacuous `True`.
-/

open CategoryTheory Bicategory TricategoryStruct

namespace CategoryTheory.TriDual.Op.CompTests

universe x w v u

section Transport

variable {B : Type u} [TricategoryStruct.{x, w, v, u} B] {a b c : B}
variable {m n m' n' : a ⟶ b} {p : m ⟶ m'} {q Q : m' ⟶ n'} {p' P' : m ⟶ n} {q' : n ⟶ n'}
variable (hq : q = Q) (hp : p' = P')
variable (s : p ≫ q ≅ p' ≫ q') (S : p ≫ Q ≅ P' ≫ q') (hs : HEq s S)
variable {X Y : b ⟶ c} (w : X ⟶ Y)
variable {X' Y' : a ⟶ b} (w' : X' ⟶ Y') {m₂ n₂ m₂' n₂' : b ⟶ c}
variable {p₂ : m₂ ⟶ m₂'} {q₂ Q₂ : m₂' ⟶ n₂'} {p₂' P₂' : m₂ ⟶ n₂} {q₂' : n₂ ⟶ n₂'}
variable (hq₂ : q₂ = Q₂) (hp₂ : p₂' = P₂')
variable (s₂ : p₂ ≫ q₂ ≅ p₂' ≫ q₂') (S₂ : p₂ ≫ Q₂ ≅ P₂' ≫ q₂') (hs₂ : HEq s₂ S₂)

/-- `squareTensorRight_heq` spells the eqToHom sandwich independently. -/
example (hq : q = Q) (hp : p' = P') (s : p ≫ q ≅ p' ≫ q') (S : p ≫ Q ≅ P' ≫ q')
    (hs : HEq s S) {X Y : b ⟶ c} (w : X ⟶ Y) :
    (squareTensorRight s w).hom
      = eqToHom (by rw [hq]) ≫ (squareTensorRight S w).hom ≫ eqToHom (by rw [hp]) :=
  squareTensorRight_heq hq hp s S hs w

/-- `squareTensorLeft_heq` spells the eqToHom sandwich independently. -/
example (w : X' ⟶ Y') (hq₂ : q₂ = Q₂) (hp₂ : p₂' = P₂')
    (s₂ : p₂ ≫ q₂ ≅ p₂' ≫ q₂') (S₂ : p₂ ≫ Q₂ ≅ P₂' ≫ q₂') (hs₂ : HEq s₂ S₂) :
    (squareTensorLeft w s₂).hom
      = eqToHom (by rw [hq₂]) ≫ (squareTensorLeft w S₂).hom ≫ eqToHom (by rw [hp₂]) :=
  squareTensorLeft_heq w hq₂ hp₂ s₂ S₂ hs₂

/-- Whole-iso HEq variant for right tensor. -/
example (hq : q = Q) (hp : p' = P') (s : p ≫ q ≅ p' ≫ q') (S : p ≫ Q ≅ P' ≫ q')
    (hs : HEq s S) {X Y : b ⟶ c} (w : X ⟶ Y) :
    HEq (squareTensorRight s w) (squareTensorRight S w) :=
  squareTensorRight_heq' hq hp s S hs w

/-- Whole-iso HEq variant for left tensor. -/
example (w : X' ⟶ Y') (hq₂ : q₂ = Q₂) (hp₂ : p₂' = P₂')
    (s₂ : p₂ ≫ q₂ ≅ p₂' ≫ q₂') (S₂ : p₂ ≫ Q₂ ≅ P₂' ≫ q₂') (hs₂ : HEq s₂ S₂) :
    HEq (squareTensorLeft w s₂) (squareTensorLeft w S₂) :=
  squareTensorLeft_heq' w hq₂ hp₂ s₂ S₂ hs₂

end Transport

section OpBridge

open CategoryTheory.TriDual

variable {B : Type u} [TricategoryStruct.{x, w, v, u} B]

/-- Exact swapped compositor equation for `Op`. -/
example {a b c : Op B} {X Y Z : a ⟶ b} {m n r : b ⟶ c}
    (f₁ : X ⟶ Y) (f₂ : m ⟶ n) (g₁ : Y ⟶ Z) (g₂ : n ⟶ r) :
    (TricategoryStruct.comp' (B := Op B)).mapComp (a := (X, m)) (b := (Y, n)) (c := (Z, r))
        (f₁, f₂) (g₁, g₂)
      = (TricategoryStruct.comp' (B := B)).mapComp (a := (m, X)) (b := (n, Y)) (c := (r, Z))
          (f₂, f₁) (g₂, g₁) :=
  Op.mapComp_op f₁ f₂ g₁ g₂

/-- Op squareTensor left equals B squareTensor right with swapped arguments. -/
example {a b c : Op B} {X Y : a ⟶ b} (w : X ⟶ Y) {m n m' n' : b ⟶ c}
    {p : m ⟶ m'} {q : m' ⟶ n'} {p' : m ⟶ n} {q' : n ⟶ n'} (s : p ≫ q ≅ p' ≫ q') :
    squareTensorLeft (B := Op B) w s = squareTensorRight (B := B) s w :=
  Op.squareTensorLeft_op w s

/-- Op squareTensor right equals B squareTensor left with swapped arguments. -/
example {a b c : Op B} {m n m' n' : a ⟶ b}
    {p : m ⟶ m'} {q : m' ⟶ n'} {p' : m ⟶ n} {q' : n ⟶ n'} (s : p ≫ q ≅ p' ≫ q')
    {X Y : b ⟶ c} (w : X ⟶ Y) :
    squareTensorRight (B := Op B) s w = squareTensorLeft (B := B) w s :=
  Op.squareTensorRight_op s w

end OpBridge

end CategoryTheory.TriDual.Op.CompTests
