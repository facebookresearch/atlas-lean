/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
Copyright (c) 2026 Tsutomu Okano. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.CategoryTheory.Adjunction.Limits
public import MathlibExt.CategoryTheory.Monoidal.Cartesian.InternalRingAdjunction

/-!
# Cartesian equivalences on internal rings

The two functors of a Cartesian equivalence transport rings along the canonical comparisons
for the chosen finite products. The resulting ring equivalence uses the original adjunction;
in particular, its unit and counit have the original carrier arrows.
-/

public noncomputable section

open CategoryTheory Functor

namespace CategoryTheory.Equivalence

universe u₁ u₂ v₁ v₂

variable {C : Type u₁} [Category.{v₁} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {D : Type u₂} [Category.{v₂} D] [CartesianMonoidalCategory D] [BraidedCategory D]

private theorem ringIsoOfCarrierIso {R S : RingObjCat C} (f : R ⟶ S)
    [h : IsIso f.hom] : IsIso f := by
  let e := asIso f.hom
  let a := AddMon.mkIso' e
  let m := Mon.mkIso' e
  let i : R ≅ S :=
    { hom := f
      inv :=
        { hom := e.inv
          isRingHom :=
            { toIsAddMonHom := a.inv.isAddMonHom_hom
              toIsMonHom := m.inv.isMonHom_hom } }
      hom_inv_id := RingObjCat.hom_ext e.hom_inv_id
      inv_hom_id := RingObjCat.hom_ext e.inv_hom_id }
  exact i.isIso_hom

/-- Lift a Cartesian equivalence to internal rings using the chosen finite products,
with the carrier equivalence's original forward and inverse maps, unit and counit. -/
def internalRingEquivalence (e : C ≌ D) : RingObjCat C ≌ RingObjCat D := by
  letI : e.functor.Braided := Functor.Braided.ofChosenFiniteProducts _
  letI : e.inverse.Braided := Functor.Braided.ofChosenFiniteProducts _
  let q := e.toAdjunction.mapRingObjAdjunction
  letI (R : RingObjCat C) : IsIso (q.unit.app R) :=
    ringIsoOfCarrierIso (q.unit.app R) (h := (e.unitIso.app R.X).isIso_hom)
  letI (S : RingObjCat D) : IsIso (q.counit.app S) :=
    ringIsoOfCarrierIso (q.counit.app S) (h := (e.counitIso.app S.X).isIso_hom)
  exact q.toEquivalence

end CategoryTheory.Equivalence
