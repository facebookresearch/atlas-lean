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

public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# Adjoint equivalences from bicategorical adjunctions

This file upgrades a bicategorical adjunction with invertible unit and counit
to an adjoint equivalence.  Composing adjoint equivalences through their
underlying adjunctions retains the unit and counit supplied by
`Bicategory.Adjunction.comp`, unlike composition through an arbitrary
specified equivalence followed by adjointification.

## Main definitions

* `Bicategory.Adjunction.toEquivalence` upgrades an adjunction whose unit and
  counit are isomorphisms.
* `Bicategory.Equivalence.transViaAdjunction` composes adjoint equivalences
  while preserving the composite adjunction data.
-/

@[expose] public section

namespace CategoryTheory

open Bicategory

universe w v u

namespace Bicategory

variable {B : Type u} [Bicategory.{w, v} B]
  {a b c : B} {f : a ⟶ b} {g : b ⟶ a}

namespace Adjunction

/-- Upgrade an adjunction with invertible unit and counit to an adjoint
equivalence, retaining both isomorphisms. -/
noncomputable def toEquivalence (adj : f ⊣ g)
    [IsIso adj.unit] [IsIso adj.counit] : a ≌ b where
  hom := f
  inv := g
  unit := asIso adj.unit
  counit := asIso adj.counit
  left_triangle := by
    apply Iso.ext
    simpa only [leftZigzagIso_hom, asIso_hom, Iso.trans_hom,
      Iso.symm_hom] using adj.left_triangle

@[simp]
theorem toEquivalence_hom (adj : f ⊣ g)
    [IsIso adj.unit] [IsIso adj.counit] :
    adj.toEquivalence.hom = f :=
  rfl

@[simp]
theorem toEquivalence_inv (adj : f ⊣ g)
    [IsIso adj.unit] [IsIso adj.counit] :
    adj.toEquivalence.inv = g :=
  rfl

@[simp]
theorem toEquivalence_unit_hom (adj : f ⊣ g)
    [IsIso adj.unit] [IsIso adj.counit] :
    adj.toEquivalence.unit.hom = adj.unit := by
  simp [toEquivalence]

@[simp]
theorem toEquivalence_counit_hom (adj : f ⊣ g)
    [IsIso adj.unit] [IsIso adj.counit] :
    adj.toEquivalence.counit.hom = adj.counit := by
  simp [toEquivalence]

end Adjunction

namespace Equivalence

/-- Compose adjoint equivalences through composition of their underlying
adjunctions.  The resulting unit and counit are those of `Adjunction.comp`;
in particular, the counit is not replaced by adjointification. -/
noncomputable def transViaAdjunction (e : a ≌ b) (h : b ≌ c) : a ≌ c :=
  let adj := e.adj.comp h.adj
  let _ : IsIso e.adj.unit := by
    change IsIso e.unit.hom
    infer_instance
  let _ : IsIso e.adj.counit := by
    change IsIso e.counit.hom
    infer_instance
  let _ : IsIso h.adj.unit := by
    change IsIso h.unit.hom
    infer_instance
  let _ : IsIso h.adj.counit := by
    change IsIso h.counit.hom
    infer_instance
  let _ : IsIso adj.unit := by
    dsimp only [adj, Adjunction.comp, Adjunction.compUnit,
      bicategoricalComp]
    infer_instance
  let _ : IsIso adj.counit := by
    dsimp only [adj, Adjunction.comp, Adjunction.compCounit,
      bicategoricalComp]
    infer_instance
  adj.toEquivalence

@[simp]
theorem transViaAdjunction_hom (e : a ≌ b) (h : b ≌ c) :
    (e.transViaAdjunction h).hom = e.hom ≫ h.hom :=
  rfl

@[simp]
theorem transViaAdjunction_inv (e : a ≌ b) (h : b ≌ c) :
    (e.transViaAdjunction h).inv = h.inv ≫ e.inv :=
  rfl

@[simp]
theorem transViaAdjunction_unit_hom (e : a ≌ b) (h : b ≌ c) :
    (e.transViaAdjunction h).unit.hom =
      Adjunction.compUnit e.adj h.adj := by
  let adj := e.adj.comp h.adj
  let _ : IsIso e.adj.unit := by
    change IsIso e.unit.hom
    infer_instance
  let _ : IsIso e.adj.counit := by
    change IsIso e.counit.hom
    infer_instance
  let _ : IsIso h.adj.unit := by
    change IsIso h.unit.hom
    infer_instance
  let _ : IsIso h.adj.counit := by
    change IsIso h.counit.hom
    infer_instance
  let _ : IsIso adj.unit := by
    dsimp only [adj, Adjunction.comp, Adjunction.compUnit,
      bicategoricalComp]
    infer_instance
  let _ : IsIso adj.counit := by
    dsimp only [adj, Adjunction.comp, Adjunction.compCounit,
      bicategoricalComp]
    infer_instance
  change (adj.toEquivalence).unit.hom = adj.unit
  exact Adjunction.toEquivalence_unit_hom adj

@[simp]
theorem transViaAdjunction_counit_hom (e : a ≌ b) (h : b ≌ c) :
    (e.transViaAdjunction h).counit.hom =
      Adjunction.compCounit e.adj h.adj := by
  let adj := e.adj.comp h.adj
  let _ : IsIso e.adj.unit := by
    change IsIso e.unit.hom
    infer_instance
  let _ : IsIso e.adj.counit := by
    change IsIso e.counit.hom
    infer_instance
  let _ : IsIso h.adj.unit := by
    change IsIso h.unit.hom
    infer_instance
  let _ : IsIso h.adj.counit := by
    change IsIso h.counit.hom
    infer_instance
  let _ : IsIso adj.unit := by
    dsimp only [adj, Adjunction.comp, Adjunction.compUnit,
      bicategoricalComp]
    infer_instance
  let _ : IsIso adj.counit := by
    dsimp only [adj, Adjunction.comp, Adjunction.compCounit,
      bicategoricalComp]
    infer_instance
  change (adj.toEquivalence).counit.hom = adj.counit
  exact Adjunction.toEquivalence_counit_hom adj

end Equivalence

end Bicategory

end CategoryTheory
