/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua, Avocado
-/

module

public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
public import Mathlib.CategoryTheory.Bicategory.Product

/-!
# Specified equivalences in a bicategory

This file provides the narrow definition of a specified equivalence in a
bicategory: a pair of 1-cells equipped with chosen invertible unit and
counit 2-cells, with no triangle axiom. Gurski Definition 4.4.1 (2) and
Remark 4.4.2.

It is the generic home previously duplicated in `Biequivalence.lean` and
`Braided.lean` (as `Inv1`). The braided module now views `Inv1` as a
compatibility wrapper over this type.

We keep this module intentionally minimal (chosen inverse data only, no
triangle axioms). It supplies:

* `Bicategory.SpecifiedEquivalence` structure
* `adjointify` upgrading to `a ≌ b` (Mathlib adjoint equivalence)
* `ofEquivalence`, `id`, `symm`, `trans`, `prod`
* `Equivalence.changeInv` changing only the chosen inverse along an iso
  (forward 1-cell unchanged; unit/counit transported along the iso)
* Generic edge-reversal operations corresponding to the braided-local
  constructions `bendR`, `bendL`, `mate`, implemented via the
  `⊗≫`-coherence operator which inserts associators and unitors:

  - `bendR`: from `p ≫ e.hom ≅ r` obtain `p ≅ r ≫ e.inv`
  - `bendL`: from `e.hom ≫ q ≅ r` obtain `q ≅ e.inv ≫ r`
  - `mate`: from `e.hom ≅ f.hom` obtain `f.inv ≅ e.inv`

The adjoint-equivalence API also provides `Equivalence.prod`, retaining
both original component caps definitionally, with whole-field readbacks.

No global instances are declared. Universes follow `Bicategory.{w, v}`.
-/

@[expose] public section

namespace CategoryTheory

open Bicategory

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

namespace Bicategory

variable {B : Type u₁} [Bicategory.{w₁, v₁} B]

/-- A specified equivalence in a bicategory: a pair of 1-cells with invertible
unit and counit, no triangle axiom. Gurski Definition 4.4.1 (2). -/
structure SpecifiedEquivalence (a b : B) where
  /-- Forward 1-cell of the equivalence. -/
  hom : a ⟶ b
  /-- Inverse 1-cell of the equivalence. -/
  inv : b ⟶ a
  /-- Unit isomorphism `𝟙 a ≅ hom ≫ inv`. -/
  unit : 𝟙 a ≅ hom ≫ inv
  /-- Counit isomorphism `inv ≫ hom ≅ 𝟙 b`. -/
  counit : inv ≫ hom ≅ 𝟙 b

namespace SpecifiedEquivalence

variable {a b c : B}

/-- Upgrade a specified equivalence to an adjoint equivalence, keeping `hom`
and `inv` definitionally. Gurski Remark 4.4.2, Mathlib
`Equivalence.mkOfAdjointifyCounit`. -/
def adjointify (e : SpecifiedEquivalence a b) : a ≌ b :=
  Equivalence.mkOfAdjointifyCounit e.unit e.counit

@[simp] lemma adjointify_hom (e : SpecifiedEquivalence a b) : e.adjointify.hom = e.hom := rfl
@[simp] lemma adjointify_inv (e : SpecifiedEquivalence a b) : e.adjointify.inv = e.inv := rfl
@[simp] lemma adjointify_unit (e : SpecifiedEquivalence a b) : e.adjointify.unit = e.unit := rfl

/-- Every adjoint equivalence yields a specified one by forgetting the triangle. -/
def ofEquivalence (e : a ≌ b) : SpecifiedEquivalence a b where
  hom := e.hom
  inv := e.inv
  unit := e.unit
  counit := e.counit

@[simp] lemma ofEquivalence_hom (e : a ≌ b) : (ofEquivalence e).hom = e.hom := rfl
@[simp] lemma ofEquivalence_inv (e : a ≌ b) : (ofEquivalence e).inv = e.inv := rfl

/-- Identity specified equivalence. -/
def id (a : B) : SpecifiedEquivalence a a := ofEquivalence (Equivalence.id a)

/-- Reverse a specified equivalence. -/
def symm (e : SpecifiedEquivalence a b) : SpecifiedEquivalence b a where
  hom := e.inv
  inv := e.hom
  unit := e.counit.symm
  counit := e.unit.symm

@[simp] lemma symm_hom (e : SpecifiedEquivalence a b) : e.symm.hom = e.inv := rfl
@[simp] lemma symm_inv (e : SpecifiedEquivalence a b) : e.symm.inv = e.hom := rfl

/-- Composition of specified equivalences. The unit and counit are obtained by
pasting the two given isos with associators and unitors. -/
@[simps hom inv]
def trans (e : SpecifiedEquivalence a b) (f : SpecifiedEquivalence b c) :
    SpecifiedEquivalence a c where
  hom := e.hom ≫ f.hom
  inv := f.inv ≫ e.inv
  unit :=
    e.unit ≪≫
      (whiskerLeftIso e.hom ((λ_ e.inv).symm ≪≫ whiskerRightIso f.unit e.inv ≪≫
        α_ f.hom f.inv e.inv)) ≪≫ (α_ e.hom f.hom (f.inv ≫ e.inv)).symm
  counit :=
    α_ f.inv e.inv (e.hom ≫ f.hom) ≪≫
      whiskerLeftIso f.inv ((α_ e.inv e.hom f.hom).symm ≪≫
        whiskerRightIso e.counit f.hom ≪≫ λ_ f.hom) ≪≫ f.counit

/-- Product of specified equivalences in a product bicategory. -/
@[simps hom inv]
def prod {P : Type u₂} [Bicategory.{w₂, v₂} P] {Q : Type u₃} [Bicategory.{w₃, v₃} Q]
    {p p' : P} {q q' : Q} (e : SpecifiedEquivalence p p') (f : SpecifiedEquivalence q q') :
    SpecifiedEquivalence (p, q) (p', q') where
  hom := (e.hom, f.hom)
  inv := (e.inv, f.inv)
  unit := e.unit.prod f.unit
  counit := e.counit.prod f.counit

/-! ### Generic edge-reversal operations

These correspond to the braided-local `Inv1` operations `bendR`, `bendL`,
`mate`. They are generic to any bicategory and use the `≪⊗≫`-coherence
operator (`bicategoricalIsoComp`) to insert associators and unitors.
No triangle axioms are required; we only use the chosen `unit` / `counit`.

* `bendR`: from `p ≫ e.hom ≅ r` obtain `p ≅ r ≫ e.inv`
* `bendL`: from `e.hom ≫ q ≅ r` obtain `q ≅ e.inv ≫ r`
* `mate`: from `e.hom ≅ f.hom` obtain `f.inv ≅ e.inv`
-/

/-- Generic `bendR`: from `p ≫ e.hom ≅ r` obtain `p ≅ r ≫ e.inv`.

Mirrors `Braided.lean` `Inv1.bendR` but works for any specified equivalence.
The `⊗≫` operator inserts the required `ρ` / `α` coherences. -/
def bendR {a' b' c' : B} {p : a' ⟶ b'} {r : a' ⟶ c'}
    (e : SpecifiedEquivalence b' c') (θ : p ≫ e.hom ≅ r) : p ≅ r ≫ e.inv :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso p e.unit ≪⊗≫ whiskerRightIso θ e.inv

/-- Generic `bendL`: from `e.hom ≫ q ≅ r` obtain `q ≅ e.inv ≫ r`. -/
def bendL {a' b' c' : B} {q : b' ⟶ c'} {r : a' ⟶ c'}
    (e : SpecifiedEquivalence a' b') (θ : e.hom ≫ q ≅ r) : q ≅ e.inv ≫ r :=
  Iso.refl _ ≪⊗≫ whiskerRightIso e.counit.symm q ≪⊗≫ whiskerLeftIso e.inv θ

/-- Generic `mate`: from `e.hom ≅ f.hom` obtain `f.inv ≅ e.inv`.

This is conjugation by the chosen units/counits, no zigzag needed. -/
def mate {a' b' : B} (e f : SpecifiedEquivalence a' b') (θ : e.hom ≅ f.hom) :
    f.inv ≅ e.inv :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso f.inv e.unit ≪⊗≫
    whiskerLeftIso f.inv (whiskerRightIso θ e.inv) ≪⊗≫
    whiskerRightIso f.counit e.inv ≪⊗≫ Iso.refl _

/-- Turn a forward equivalence square into the naturality isomorphism between
the chosen inverse 1-cells.

The input has the orientation of a strong transformation from `P` to `Q`;
the output has the orientation required by its pointwise chosen inverse. -/
def inverseNaturalityIso {PX QX PY QY : B}
    (eX : SpecifiedEquivalence PX QX)
    (eY : SpecifiedEquivalence PY QY)
    (p : PX ⟶ PY) (q : QX ⟶ QY)
    (n : p ≫ eY.hom ≅ eX.hom ≫ q) :
    q ≫ eY.inv ≅ eX.inv ≫ p :=
  eX.bendL
    ((α_ eX.hom q eY.inv).symm ≪≫ (eY.bendR n).symm)

end SpecifiedEquivalence

namespace Equivalence

variable {a b : B}

/-- Compatibility method `Equivalence.toSpecified` exposing the specified form
as a method. This is the canonical home beside `SpecifiedEquivalence.ofEquivalence`;
`Biequivalence` previously defined a duplicate which has been removed. -/
def toSpecified (e : a ≌ b) : SpecifiedEquivalence a b :=
  SpecifiedEquivalence.ofEquivalence e

@[simp] lemma toSpecified_hom (e : a ≌ b) : e.toSpecified.hom = e.hom :=
  rfl

@[simp] lemma toSpecified_inv (e : a ≌ b) : e.toSpecified.inv = e.inv :=
  rfl

section Product

variable {P : Type u₂} [Bicategory.{w₂, v₂} P]
  {Q : Type u₃} [Bicategory.{w₃, v₃} Q]
  {p p' : P} {q q' : Q}

/-- Product of two adjoint equivalences, retaining both original chosen caps. -/
def prod (E : p ≌ p') (F : q ≌ q') : (p, q) ≌ (p', q') where
  hom := (E.hom, F.hom)
  inv := (E.inv, F.inv)
  unit := E.unit.prod F.unit
  counit := E.counit.prod F.counit
  left_triangle := Iso.ext (Prod.ext E.left_triangle_hom F.left_triangle_hom)

/-- The product forward cell is the pair of the original forward cells. -/
@[simp] theorem prod_hom (E : p ≌ p') (F : q ≌ q') :
    (E.prod F).hom = (E.hom, F.hom) := rfl

/-- The product inverse is the pair of the original chosen inverses. -/
@[simp] theorem prod_inv (E : p ≌ p') (F : q ≌ q') :
    (E.prod F).inv = (E.inv, F.inv) := rfl

/-- The entire product unit is the product of the original unit Isos. -/
@[simp] theorem prod_unit (E : p ≌ p') (F : q ≌ q') :
    (E.prod F).unit = E.unit.prod F.unit := rfl

/-- The entire product counit is the product of the original counit Isos. -/
@[simp] theorem prod_counit (E : p ≌ p') (F : q ≌ q') :
    (E.prod F).counit = E.counit.prod F.counit := rfl

end Product

/-- Change the chosen inverse of an adjoint equivalence along an isomorphism,
preserving the forward 1-cell. The unit and counit are transported along `i`.
Nonclaim: the forward 1-cell is unchanged; only the chosen inverse is replaced. -/
def changeInv (e : a ≌ b) {g : b ⟶ a} (i : g ≅ e.inv) : a ≌ b where
  hom := e.hom
  inv := g
  unit := e.unit ≪≫ Bicategory.whiskerLeftIso e.hom i.symm
  counit := Bicategory.whiskerRightIso i e.hom ≪≫ e.counit
  left_triangle := by
    apply Iso.ext
    simp only [Bicategory.leftZigzagIso_hom, Iso.trans_hom,
      Bicategory.whiskerRightIso_hom, Bicategory.whiskerLeftIso_hom]
    dsimp only [Bicategory.leftZigzag, bicategoricalComp, BicategoricalCoherence.iso]
    simp only [Iso.trans_hom, Iso.refl_hom,
      Bicategory.whiskerRightIso_hom,
      Bicategory.id_whiskerRight,
      Category.comp_id]
    simp only [Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp]
    simp only [Category.assoc]
    simp only [Bicategory.associator_naturality_middle_assoc]
    simp only [← Bicategory.whiskerLeft_comp]
    simp only [← Category.assoc]
    simp only [← Bicategory.comp_whiskerRight]
    simp only [Iso.symm_hom]
    simp only [Iso.inv_hom_id]
    simp only [Bicategory.id_whiskerRight, Category.id_comp]
    calc
      _ = Bicategory.leftZigzag e.unit.hom e.counit.hom := by bicategory
      _ = _ := e.left_triangle_hom

/-- Forward projection of `changeInv`: exposes that the forward 1-cell is unchanged. -/
@[simp] theorem changeInv_hom (e : a ≌ b) {g : b ⟶ a} (i : g ≅ e.inv) :
    (changeInv e i).hom = e.hom := rfl

/-- Inverse projection of `changeInv`: exposes the replacement inverse `g`. -/
@[simp] theorem changeInv_inv (e : a ≌ b) {g : b ⟶ a} (i : g ≅ e.inv) :
    (changeInv e i).inv = g := rfl

/-- Unit projection of `changeInv`: exposes the unit transported forward along `i.symm`
by left whiskering with `e.hom`. -/
@[simp] theorem changeInv_unit (e : a ≌ b) {g : b ⟶ a} (i : g ≅ e.inv) :
    (changeInv e i).unit =
      e.unit ≪≫ Bicategory.whiskerLeftIso e.hom i.symm := rfl

/-- Counit projection of `changeInv`: exposes the counit transported forward along `i`
by right whiskering with `e.hom`. -/
@[simp] theorem changeInv_counit (e : a ≌ b) {g : b ⟶ a} (i : g ≅ e.inv) :
    (changeInv e i).counit =
      Bicategory.whiskerRightIso i e.hom ≪≫ e.counit := rfl

end Equivalence

end Bicategory

end CategoryTheory
