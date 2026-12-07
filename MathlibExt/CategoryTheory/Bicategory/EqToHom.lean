/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

module

public import Mathlib.CategoryTheory.Bicategory.Basic
public import Mathlib.CategoryTheory.EqToHom

/-!
# Equality-induced boundary 1-cells in a bicategory

This module supplies the endpoint-safe bicategorical rectangle determined by
heterogeneously equal 1-cells. It is the bicategorical analogue of transporting
a morphism across equal source and target objects, retaining the chosen unitors
instead of assuming strict unit laws.

## Main definition

* `Bicategory.isoCompEqToHomOfHEq`: the canonical rectangle from a heterogeneous
  equality of 1-cells and equalities of both endpoint objects.
-/

@[expose] public section

namespace CategoryTheory.Bicategory

universe w v u

variable {C : Type u} [Bicategory.{w, v} C]

/-- Heterogeneous equality of 1-cells supplies an isomorphism across
equality-induced boundary 1-cells, without assuming the bicategory is strict. -/
def isoCompEqToHomOfHEq {a a' b b' : C} (ha : a = a') (hb : b = b')
    {f : a ⟶ b} {g : a' ⟶ b'} (hfg : HEq f g) :
    f ≫ eqToHom hb ≅ eqToHom ha ≫ g := by
  cases ha
  cases hb
  have h : f = g := eq_of_heq hfg
  subst g
  exact ρ_ f ≪≫ (λ_ f).symm

/-- The hom of the equality-boundary rectangle is heterogeneously equal to
the canonical right-unitor/left-unitor word at its original horizontal cell. -/
theorem isoCompEqToHomOfHEq_hom_heq {a a' b b' : C}
    (ha : a = a') (hb : b = b') {f : a ⟶ b} {g : a' ⟶ b'}
    (hfg : HEq f g) :
    HEq (isoCompEqToHomOfHEq ha hb hfg).hom
      ((ρ_ f).hom ≫ (λ_ f).inv) := by
  cases ha
  cases hb
  have h : f = g := eq_of_heq hfg
  subst g
  rfl

/-- The inverse of the equality-boundary rectangle is heterogeneously equal
to the reverse left-unitor/right-unitor word. -/
theorem isoCompEqToHomOfHEq_inv_heq {a a' b b' : C}
    (ha : a = a') (hb : b = b') {f : a ⟶ b} {g : a' ⟶ b'}
    (hfg : HEq f g) :
    HEq (isoCompEqToHomOfHEq ha hb hfg).inv
      ((λ_ f).hom ≫ (ρ_ f).inv) := by
  cases ha
  cases hb
  have h : f = g := eq_of_heq hfg
  subst g
  rfl

/-- Transport an isomorphism of parallel 1-cells across equality-induced
source and target boundaries, allowing the transported target cell to be
specified by heterogeneous equality. -/
def transportIsoOfHEq {a a' b b' : C} (ha : a = a') (hb : b = b')
    {x : a ⟶ a'} {y : b ⟶ b'} (hx : x = eqToHom ha) (hy : y = eqToHom hb)
    {l flat : a ⟶ b} {r : a' ⟶ b'} (core : l ≅ flat) (hk : HEq flat r) :
    l ≫ y ≅ x ≫ r :=
  whiskerLeftIso l (eqToIso hy) ≪≫
    whiskerRightIso core (eqToHom hb) ≪≫
    isoCompEqToHomOfHEq ha hb hk ≪≫
    whiskerRightIso (eqToIso hx).symm r

end CategoryTheory.Bicategory
