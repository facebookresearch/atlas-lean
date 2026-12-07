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

public import MathlibExt.CategoryTheory.Tricategory.Duality.Coop
public import MathlibExt.CategoryTheory.Tricategory.Basic
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Duality.Coop

/-!
# `T^{coop}` square tensor bridges

`Coop` square-tensor `HEq` bridges.

-/

@[expose] public section

namespace CategoryTheory
namespace TriDual
namespace Coop

open CategoryTheory.TricategoryStruct
open CategoryTheory.Bicategory
open CategoryTheory.Pseudofunctor

universe x w v u

variable {B : Type u} [TricategoryStruct.{x, w, v, u} B]

section PseudofunctorCoop

universe w₁ v₁ u₁ w₂ v₂ u₂

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {D : Type u₂} [Bicategory.{w₂, v₂} D]
variable (F : A ⥤ᵖ D) {a b c : _root_.CategoryTheory.Coop A} (f : a ⟶ b) (g : b ⟶ c)

theorem pseudofunctor_coop_mapComp_hom :
    ((Pseudofunctor.coop F).mapComp f g).hom =
      (F.mapComp (_root_.CategoryTheory.Coop.toB g) (_root_.CategoryTheory.Coop.toB f)).inv := rfl

theorem pseudofunctor_coop_mapComp_inv :
    ((Pseudofunctor.coop F).mapComp f g).inv =
      (F.mapComp (_root_.CategoryTheory.Coop.toB g) (_root_.CategoryTheory.Coop.toB f)).hom := rfl

end PseudofunctorCoop

section SquareTensorRight

variable {a b c : B}
variable {m n mprime nprime : a ⟶ b}
variable {p : mprime ⟶ m} {q : nprime ⟶ mprime} {pprime : n ⟶ m} {qprime : nprime ⟶ n}
variable (s : q ≫ p ≅ qprime ≫ pprime)
variable {x y : b ⟶ c} (w : y ⟶ x)

theorem squareTensorRight_coop_hom :
    HEq
      ((squareTensorRight (B := TriDual.Coop B) (a := of a) (b := of b) (c := of c)
          (m := m) (n := n) (m' := mprime) (n' := nprime)
          (p := p) (q := q) (p' := pprime) (q' := qprime)
          (s := ⟨s.inv, s.hom, s.hom_inv_id, s.inv_hom_id⟩)
          (x := x) (y := y) (w := w)).hom)
      ((squareTensorRight (B := B) (a := a) (b := b) (c := c)
          (m := nprime) (n := mprime) (m' := n) (n' := m)
          (p := qprime) (q := pprime) (p' := q) (q' := p)
          (s := s.symm) (x := y) (y := x) (w := w)).hom) := by
  dsimp only [squareTensorRight, TriDual.Coop.tricategoryStruct,
    _root_.CategoryTheory.Coop.bicategory, _root_.CategoryTheory.Coop.homCategory,
    CategoryStruct.comp, Pseudofunctor.coop, TricategoryStruct.comp',
    _root_.CategoryTheory.Coop.toB, of, unob, Iso.symm, Iso.trans, Iso.hom, Iso.inv, Iso.prod,
    PrelaxFunctor.map₂Iso, PrelaxFunctor.mapFunctor, Functor.map]
  exact heq_of_eq (Category.assoc _ _ _)

theorem squareTensorRight_coop_inv :
    HEq
      ((squareTensorRight (B := TriDual.Coop B) (a := of a) (b := of b) (c := of c)
          (m := m) (n := n) (m' := mprime) (n' := nprime)
          (p := p) (q := q) (p' := pprime) (q' := qprime)
          (s := ⟨s.inv, s.hom, s.hom_inv_id, s.inv_hom_id⟩)
          (x := x) (y := y) (w := w)).inv)
      ((squareTensorRight (B := B) (a := a) (b := b) (c := c)
          (m := nprime) (n := mprime) (m' := n) (n' := m)
          (p := qprime) (q := pprime) (p' := q) (q' := p)
          (s := s.symm) (x := y) (y := x) (w := w)).inv) := by
  dsimp only [squareTensorRight, TriDual.Coop.tricategoryStruct,
    _root_.CategoryTheory.Coop.bicategory, _root_.CategoryTheory.Coop.homCategory,
    CategoryStruct.comp, Pseudofunctor.coop, TricategoryStruct.comp',
    _root_.CategoryTheory.Coop.toB, of, unob, Iso.symm, Iso.trans, Iso.hom, Iso.inv, Iso.prod,
    PrelaxFunctor.map₂Iso, PrelaxFunctor.mapFunctor, Functor.map]
  exact heq_of_eq (Category.assoc _ _ _).symm

end SquareTensorRight

section SquareTensorLeft

variable {a b c : B}
variable {x y : a ⟶ b} (w : y ⟶ x)
variable {m n mprime nprime : b ⟶ c}
variable {p : mprime ⟶ m} {q : nprime ⟶ mprime} {pprime : n ⟶ m} {qprime : nprime ⟶ n}
variable (s : q ≫ p ≅ qprime ≫ pprime)

theorem squareTensorLeft_coop_hom :
    HEq
      ((squareTensorLeft (B := TriDual.Coop B) (a := of a) (b := of b) (c := of c)
          (x := x) (y := y) (w := w)
          (m := m) (n := n) (m' := mprime) (n' := nprime)
          (p := p) (q := q) (p' := pprime) (q' := qprime)
          (s := ⟨s.inv, s.hom, s.hom_inv_id, s.inv_hom_id⟩)).hom)
      ((squareTensorLeft (B := B) (a := a) (b := b) (c := c)
          (x := y) (y := x) (w := w)
          (m := nprime) (n := mprime) (m' := n) (n' := m)
          (p := qprime) (q := pprime) (p' := q) (q' := p)
          (s := s.symm)).hom) := by
  dsimp only [squareTensorLeft, TriDual.Coop.tricategoryStruct,
    _root_.CategoryTheory.Coop.bicategory, _root_.CategoryTheory.Coop.homCategory,
    CategoryStruct.comp, Pseudofunctor.coop, TricategoryStruct.comp',
    _root_.CategoryTheory.Coop.toB, of, unob, Iso.symm, Iso.trans, Iso.hom, Iso.inv, Iso.prod,
    PrelaxFunctor.map₂Iso, PrelaxFunctor.mapFunctor, Functor.map]
  exact heq_of_eq (Category.assoc _ _ _)

theorem squareTensorLeft_coop_inv :
    HEq
      ((squareTensorLeft (B := TriDual.Coop B) (a := of a) (b := of b) (c := of c)
          (x := x) (y := y) (w := w)
          (m := m) (n := n) (m' := mprime) (n' := nprime)
          (p := p) (q := q) (p' := pprime) (q' := qprime)
          (s := ⟨s.inv, s.hom, s.hom_inv_id, s.inv_hom_id⟩)).inv)
      ((squareTensorLeft (B := B) (a := a) (b := b) (c := c)
          (x := y) (y := x) (w := w)
          (m := nprime) (n := mprime) (m' := n) (n' := m)
          (p := qprime) (q := pprime) (p' := q) (q' := p)
          (s := s.symm)).inv) := by
  dsimp only [squareTensorLeft, TriDual.Coop.tricategoryStruct,
    _root_.CategoryTheory.Coop.bicategory, _root_.CategoryTheory.Coop.homCategory,
    CategoryStruct.comp, Pseudofunctor.coop, TricategoryStruct.comp',
    _root_.CategoryTheory.Coop.toB, of, unob, Iso.symm, Iso.trans, Iso.hom, Iso.inv, Iso.prod,
    PrelaxFunctor.map₂Iso, PrelaxFunctor.mapFunctor, Functor.map]
  exact heq_of_eq (Category.assoc _ _ _).symm

end SquareTensorLeft

end Coop
end TriDual
end CategoryTheory
