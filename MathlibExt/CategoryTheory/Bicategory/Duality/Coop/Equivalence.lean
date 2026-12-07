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

public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
public import MathlibExt.CategoryTheory.Bicategory.Duality.Coop
public import MathlibExt.CategoryTheory.Bicategory.Duality.Coop.Coherence
import Mathlib.Tactic.CategoryTheory.BicategoricalComp

/-!
# The `coop` dual of a bicategorical equivalence

This module constructs `e.coop : Coop.of b ≌ Coop.of a` from `e : a ≌ b`.

The underlying 1-cells are carried on the nose; objects are reversed.
Because `Coop` reverses both 1-cells and 2-cells, the unit and counit
isomorphisms are swapped: the unit of `e.coop` is built from the counit
of `e` and vice versa, with `hom`/`inv` kept but `hom_inv_id`/`inv_hom_id`
swapped to account for reversed vertical composition of 2-cells.

The triangle identity transports via the coherence bridge
`Coop.coherence_assoc` which aligns the identity padding of the
`BicategoricalCoherence` instances.

## Main definitions

* `CategoryTheory.Bicategory.Equivalence.coop` – the bi-dual of an equivalence.

-/

@[expose] public section

namespace CategoryTheory

open Bicategory

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] {a b : B}

namespace Bicategory

namespace Equivalence

/-- The bi-dual of an adjoint equivalence.

`Coop` reverses 1-cells, so `e : a ≌ b` with `hom : a ⟶ b` becomes
`Coop.of b ≌ Coop.of a` with the same underlying 1-cells. `Coop` also
reverses 2-cells, so the unit and counit are swapped: `unit` comes from
`e.counit` and `counit` from `e.unit`, with their `hom_inv_id` fields
swapped to account for reversed 2-cell composition. -/
def coop (e : a ≌ b) : Coop.of b ≌ Coop.of a where
  hom := (e.hom : Coop.of b ⟶ Coop.of a)
  inv := (e.inv : Coop.of a ⟶ Coop.of b)
  unit :=
    { hom := e.counit.hom
      inv := e.counit.inv
      hom_inv_id := e.counit.inv_hom_id
      inv_hom_id := e.counit.hom_inv_id }
  counit :=
    { hom := e.unit.hom
      inv := e.unit.inv
      hom_inv_id := e.unit.inv_hom_id
      inv_hom_id := e.unit.hom_inv_id }
  left_triangle := by
    refine Iso.ext ?_
    let f : Coop.of b ⟶ Coop.of a := e.hom
    let g : Coop.of a ⟶ Coop.of b := e.inv
    let η : 𝟙 (Coop.of b) ⟶ f ≫ g := e.counit.hom
    let ε : g ≫ f ⟶ 𝟙 (Coop.of a) := e.unit.hom
    change leftZigzag η ε = (λ_ f).hom ≫ (ρ_ f).inv
    have h := e.left_triangle_hom
    simp only [leftZigzag, bicategoricalComp, BicategoricalCoherence.refl_iso,
      BicategoricalCoherence.assoc_iso, BicategoricalCoherence.whiskerRight_iso,
      whiskerRightIso_hom, Bicategory.id_whiskerRight, Iso.trans_hom, Iso.refl_hom,
      Category.comp_id] at h
    simp only [leftZigzag, bicategoricalComp, BicategoricalCoherence.refl_iso,
      BicategoricalCoherence.assoc_iso, BicategoricalCoherence.whiskerRight_iso,
      whiskerRightIso_hom, Bicategory.id_whiskerRight, Iso.trans_hom, Iso.refl_hom,
      Category.comp_id]
    simp only [← Category.assoc]
    exact h

end Equivalence

end Bicategory

end CategoryTheory
