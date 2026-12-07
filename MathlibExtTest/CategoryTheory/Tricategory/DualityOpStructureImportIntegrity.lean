/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

import MathlibExt.CategoryTheory.Tricategory.Duality.Op
import MathlibExt.CategoryTheory.Tricategory.Duality.Op.Comp
import MathlibExt.CategoryTheory.Tricategory.Duality.Op.MapId
import MathlibExt.CategoryTheory.Tricategory.Duality.Op.WhiskeringIsos
import MathlibExtTest.CategoryTheory.Tricategory.Duality.OpTests
import MathlibExtTest.CategoryTheory.Tricategory.Duality.Op.CompTests

/-!
# The opposite tricategory: structure, cell orientation and reversal bridges

Both original test modules are imported whole. The consumers below keep an
arbitrary `TricategoryStruct` with its four independent universe parameters and
use only the named reversal equations, so every statement is the one the
production module proves, applied at an arbitrary source.

`TriDual.Op B` reverses 1-cells and keeps 2- and 3-cells, so left and right
whiskering exchange, and the structural composition pseudofunctor is
`Prod.swap ⋙ comp'`. The coherence *axioms* of the opposite tricategory
(pentagon, unit laws and their skeletons) are not part of this module family.
-/

namespace CategoryTheory.Tricategory.DualityOpStructureImportIntegrity

open CategoryTheory Bicategory TricategoryStruct
open CategoryTheory.TriDual

universe x w v u

section Structure

variable {B : Type u} [TricategoryStruct.{x, w, v, u} B]

/-- Object views are mutually inverse on the nose. -/
example (a : Op B) : Op.of (Op.unop a) = a :=
  Op.of_unop a

example (a : B) : Op.unop (Op.of a) = a :=
  Op.unop_of a

/-- `Op` is involutive, and both object views are the identity. -/
example : Op (Op B) = B :=
  Op.op_op

example (a : B) : (Op.of a : Op B) = a :=
  Op.op_of_eq a

example (a : Op B) : (Op.unop a : B) = a :=
  Op.unop_eq a

/-- The hom bicategories are shared at swapped objects. -/
example (a b : B) :
    TricategoryStruct.homBicategory (B := Op B) (Op.of a) (Op.of b) =
      TricategoryStruct.homBicategory (B := B) b a :=
  Op.homBicategory_eq a b

/-- 1-cells reverse, 2-cells do not. -/
example (a b : B) : (Op.of a ⟶ Op.of b) = (b ⟶ a) :=
  Op.hom_eq a b

example {a b : B} (f g : b ⟶ a) :
    ((f : Op.of a ⟶ Op.of b) ⟶ (g : Op.of a ⟶ Op.of b)) = (f ⟶ g) :=
  Op.hom₂_eq f g

/-- Composition reverses and identities agree. -/
example {a b c : B} (f : b ⟶ a) (g : c ⟶ b) :
    ((f : Op.of a ⟶ Op.of b) ≫ (g : Op.of b ⟶ Op.of c) : Op.of a ⟶ Op.of c) = (g ≫ f : c ⟶ a) :=
  Op.comp_eq f g

example (a : B) : (𝟙 (Op.of a) : Op.of a ⟶ Op.of a) = (𝟙 a : a ⟶ a) :=
  Op.id_eq a

end Structure

section CellOrientation

variable {B : Type u} [TricategoryStruct.{x, w, v, u} B]

/-- Whiskering exchanges sides on the nose: this is the cell-orientation content. -/
example {A' B' C' : Op B} (f : A' ⟶ B') {g h : B' ⟶ C'} (η : g ⟶ h) :
    whiskerLeft₂ (B := Op B) f η = whiskerRight₂ (B := B) η f :=
  Op.whiskerLeft_eq f η

example {A' B' C' : Op B} {f g : A' ⟶ B'} (η : f ⟶ g) (h : B' ⟶ C') :
    whiskerRight₂ (B := Op B) η h = whiskerLeft₂ (B := B) h η :=
  Op.whiskerRight_eq η h

/-- The structural composition pseudofunctor is shared at swapped arguments. -/
example (A' B' C' : Op B) (f : A' ⟶ B') (g : B' ⟶ C') :
    (TricategoryStruct.comp' (B := Op B)).obj (f, g) =
      (TricategoryStruct.comp' (B := B)).obj (g, f) :=
  Op.comp'_obj_eq A' B' C' f g

/-- Its compositor is the original compositor at swapped arguments. -/
example {a b c : Op B} {X Y Z : a ⟶ b} {m n r : b ⟶ c}
    (f₁ : X ⟶ Y) (f₂ : m ⟶ n) (g₁ : Y ⟶ Z) (g₂ : n ⟶ r) :
    (TricategoryStruct.comp' (B := Op B)).mapComp
        (a := (X, m)) (b := (Y, n)) (c := (Z, r)) (f₁, f₂) (g₁, g₂)
      = (TricategoryStruct.comp' (B := B)).mapComp
          (a := (m, X)) (b := (n, Y)) (c := (r, Z)) (f₂, f₁) (g₂, g₁) :=
  Op.mapComp_op f₁ f₂ g₁ g₂

/-- Its unitor is the original unitor at swapped arguments. -/
example {a b c : Op B} (X : a ⟶ b) (m : b ⟶ c) :
    (TricategoryStruct.comp' (B := Op B)).mapId (X, m) =
      (TricategoryStruct.comp' (B := B)).mapId (m, X) :=
  Op.mapId_op X m

/-- Both structural whiskering compositors reverse. -/
example {a b c : Op B} (f : a ⟶ b) {g h k : b ⟶ c} (u : g ⟶ h) (v : h ⟶ k) :
    whiskerLeftComp (B := Op B) f u v = whiskerRightComp (B := B) u v f :=
  Op.whiskerLeftComp_op f u v

example {a b c : Op B} {f g k : a ⟶ b} (u : f ⟶ g) (v : g ⟶ k) (h : b ⟶ c) :
    whiskerRightComp (B := Op B) u v h = whiskerLeftComp (B := B) h u v :=
  Op.whiskerRightComp_op u v h

end CellOrientation

section MapTwoIso

variable {T : Type u} [S : TricategoryStruct.{x, w, v, u} T] {a b c : T}

/-- The reversed `map₂Iso` is the original one with precisely swapped input isos. -/
example {f₀ f₁ : a ⟶ b} {g₀ g₁ : b ⟶ c}
    {eta eta' : f₀ ⟶ f₁} {theta theta' : g₀ ⟶ g₁}
    (E : eta ≅ eta') (F : theta ≅ theta') :
    (@TricategoryStruct.comp' (TriDual.Op T) (@TriDual.Op.tricategoryStruct T S)
        (TriDual.Op.of c) (TriDual.Op.of b) (TriDual.Op.of a)).map₂Iso
        (a := (g₀, f₀)) (b := (g₁, f₁))
        (f := (theta, eta)) (g := (theta', eta')) (F.prod E) =
      (@TricategoryStruct.comp' T S a b c).map₂Iso
        (a := (f₀, g₀)) (b := (f₁, g₁))
        (f := (eta, theta)) (g := (eta', theta')) (E.prod F) :=
  TricategoryStruct.map₂Iso_op E F

end MapTwoIso

/-! ## Complete declaration inventory of the imported modules -/

#check @CategoryTheory.TriDual.Op
#check @CategoryTheory.TriDual.Op.of
#check @CategoryTheory.TriDual.Op.unop
#check @CategoryTheory.TriDual.Op.of_unop
#check @CategoryTheory.TriDual.Op.unop_of
#check @CategoryTheory.TriDual.Op.op_op
#check @CategoryTheory.TriDual.Op.op_of_eq
#check @CategoryTheory.TriDual.Op.unop_eq
#check @CategoryTheory.TriDual.Op.quiver
#check @CategoryTheory.TriDual.Op.comp'Op
#check @CategoryTheory.TriDual.Op.tricategoryStruct
#check @CategoryTheory.TriDual.Op.homBicategory_eq
#check @CategoryTheory.TriDual.Op.hom_eq
#check @CategoryTheory.TriDual.Op.hom₂_eq
#check @CategoryTheory.TriDual.Op.comp_eq
#check @CategoryTheory.TriDual.Op.id_eq
#check @CategoryTheory.TriDual.Op.whiskerLeft_eq
#check @CategoryTheory.TriDual.Op.whiskerRight_eq
#check @CategoryTheory.TriDual.Op.comp'_obj_eq
#check @CategoryTheory.TricategoryStruct.squareTensorRight_heq
#check @CategoryTheory.TricategoryStruct.squareTensorLeft_heq
#check @CategoryTheory.TricategoryStruct.squareTensorRight_heq'
#check @CategoryTheory.TricategoryStruct.squareTensorLeft_heq'
#check @CategoryTheory.TriDual.Op.mapComp_op
#check @CategoryTheory.TriDual.Op.squareTensorLeft_op
#check @CategoryTheory.TriDual.Op.squareTensorRight_op
#check @CategoryTheory.TriDual.Op.mapId_op
#check @CategoryTheory.TricategoryStruct.map₂Iso_op
#check @CategoryTheory.TriDual.Op.whiskerLeftComp_op
#check @CategoryTheory.TriDual.Op.whiskerRightComp_op

end CategoryTheory.Tricategory.DualityOpStructureImportIntegrity
