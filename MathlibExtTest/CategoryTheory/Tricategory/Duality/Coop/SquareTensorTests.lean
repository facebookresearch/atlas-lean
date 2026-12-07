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
import MathlibExt.CategoryTheory.Tricategory.Duality.Coop.SquareTensor

/-!
# `T^{coop}` square tensor bridge tests

Six regression tests spelling all public declarations for arbitrary `TricategoryStruct`.
-/

namespace CategoryTheory.TriDual.Coop.SquareTensorTests

open CategoryTheory CategoryTheory.TricategoryStruct
open CategoryTheory.Bicategory CategoryTheory.Pseudofunctor
open CategoryTheory.TriDual CategoryTheory.TriDual.Coop

universe x w v u w₁ v₁ u₁ w₂ v₂ u₂

variable {B : Type u} [TricategoryStruct.{x, w, v, u} B]
variable {A : Type u₁} [Bicategory.{w₁, v₁} A]
variable {D : Type u₂} [Bicategory.{w₂, v₂} D]

example (F : A ⥤ᵖ D) {a b c : _root_.CategoryTheory.Coop A} (f : a ⟶ b) (g : b ⟶ c) :
    ((Pseudofunctor.coop F).mapComp f g).hom =
      (F.mapComp (_root_.CategoryTheory.Coop.toB g) (_root_.CategoryTheory.Coop.toB f)).inv :=
  pseudofunctor_coop_mapComp_hom F f g

example (F : A ⥤ᵖ D) {a b c : _root_.CategoryTheory.Coop A} (f : a ⟶ b) (g : b ⟶ c) :
    ((Pseudofunctor.coop F).mapComp f g).inv =
      (F.mapComp (_root_.CategoryTheory.Coop.toB g) (_root_.CategoryTheory.Coop.toB f)).hom :=
  pseudofunctor_coop_mapComp_inv F f g

variable {a b c : B}
variable {m n mprime nprime : a ⟶ b}
variable {p : mprime ⟶ m} {q : nprime ⟶ mprime} {pprime : n ⟶ m} {qprime : nprime ⟶ n}
variable (s : q ≫ p ≅ qprime ≫ pprime)
variable {x y : b ⟶ c} (w : y ⟶ x)

example :
    HEq
      ((squareTensorRight (B := TriDual.Coop B) (a := of a) (b := of b) (c := of c)
          (m := m) (n := n) (m' := mprime) (n' := nprime)
          (p := p) (q := q) (p' := pprime) (q' := qprime)
          (s := ⟨s.inv, s.hom, s.hom_inv_id, s.inv_hom_id⟩)
          (x := x) (y := y) (w := w)).hom)
      ((squareTensorRight (B := B) (a := a) (b := b) (c := c)
          (m := nprime) (n := mprime) (m' := n) (n' := m)
          (p := qprime) (q := pprime) (p' := q) (q' := p)
          (s := s.symm) (x := y) (y := x) (w := w)).hom) :=
  squareTensorRight_coop_hom s w

example :
    HEq
      ((squareTensorRight (B := TriDual.Coop B) (a := of a) (b := of b) (c := of c)
          (m := m) (n := n) (m' := mprime) (n' := nprime)
          (p := p) (q := q) (p' := pprime) (q' := qprime)
          (s := ⟨s.inv, s.hom, s.hom_inv_id, s.inv_hom_id⟩)
          (x := x) (y := y) (w := w)).inv)
      ((squareTensorRight (B := B) (a := a) (b := b) (c := c)
          (m := nprime) (n := mprime) (m' := n) (n' := m)
          (p := qprime) (q := pprime) (p' := q) (q' := p)
          (s := s.symm) (x := y) (y := x) (w := w)).inv) :=
  squareTensorRight_coop_inv s w

variable {a' b' c' : B} {x' y' : a' ⟶ b'} (w' : y' ⟶ x')
variable {m' n' mp np : b' ⟶ c'} {pp : mp ⟶ m'} {qq : np ⟶ mp} {pp' : n' ⟶ m'} {qq' : np ⟶ n'}
variable (s' : qq ≫ pp ≅ qq' ≫ pp')

example :
    HEq
      ((squareTensorLeft (B := TriDual.Coop B) (a := of a') (b := of b') (c := of c')
          (x := x') (y := y') (w := w')
          (m := m') (n := n') (m' := mp) (n' := np)
          (p := pp) (q := qq) (p' := pp') (q' := qq')
          (s := ⟨s'.inv, s'.hom, s'.hom_inv_id, s'.inv_hom_id⟩)).hom)
      ((squareTensorLeft (B := B) (a := a') (b := b') (c := c')
          (x := y') (y := x') (w := w')
          (m := np) (n := mp) (m' := n') (n' := m')
          (p := qq') (q := pp') (p' := qq) (q' := pp)
          (s := s'.symm)).hom) :=
  squareTensorLeft_coop_hom w' s'

example :
    HEq
      ((squareTensorLeft (B := TriDual.Coop B) (a := of a') (b := of b') (c := of c')
          (x := x') (y := y') (w := w')
          (m := m') (n := n') (m' := mp) (n' := np)
          (p := pp) (q := qq) (p' := pp') (q' := qq')
          (s := ⟨s'.inv, s'.hom, s'.hom_inv_id, s'.inv_hom_id⟩)).inv)
      ((squareTensorLeft (B := B) (a := a') (b := b') (c := c')
          (x := y') (y := x') (w := w')
          (m := np) (n := mp) (m' := n') (n' := m')
          (p := qq') (q := pp') (p' := qq) (q' := pp)
          (s := s'.symm)).inv) :=
  squareTensorLeft_coop_inv w' s'

end CategoryTheory.TriDual.Coop.SquareTensorTests
