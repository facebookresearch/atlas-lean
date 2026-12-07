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
public import MathlibExt.CategoryTheory.Monoidal.Cartesian.InternalCommRingAdjunction

/-!
# Cartesian equivalences on commutative ring objects

The two functors transport commutative rings along the canonical comparisons for chosen
finite products. The lifted unit and counit use the original carrier arrows.
-/

public noncomputable section

open CategoryTheory Functor

namespace CategoryTheory.Equivalence

universe u₁ u₂ v₁ v₂

variable {C : Type u₁} [Category.{v₁} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {D : Type u₂} [Category.{v₂} D] [CartesianMonoidalCategory D] [BraidedCategory D]

private theorem isIso_of_commRingCarrierIso {R S : CommRingObjCat C} (f : R ⟶ S)
    [h : IsIso f.hom] : IsIso f := by
  let e := asIso f.hom
  let add := AddMon.mkIso' e
  let mul := Mon.mkIso' e
  let i : R ≅ S :=
    { hom := f
      inv :=
        { hom := e.inv
          isRingHom :=
            { toIsAddMonHom := add.inv.isAddMonHom_hom
              toIsMonHom := mul.inv.isMonHom_hom } }
      hom_inv_id := CommRingObjCat.hom_ext e.hom_inv_id
      inv_hom_id := CommRingObjCat.hom_ext e.inv_hom_id }
  exact i.isIso_hom

/-- Lift a Cartesian equivalence to commutative ring objects using the chosen finite products.
The functors are the original `mapCommRingObj` functors and the unit and counit come from
`Adjunction.mapCommRingObjAdjunction` on the carrier adjunction. -/
def internalCommRingEquivalence (e : C ≌ D) : CommRingObjCat C ≌ CommRingObjCat D := by
  letI : e.functor.Braided := Functor.Braided.ofChosenFiniteProducts _
  letI : e.inverse.Braided := Functor.Braided.ofChosenFiniteProducts _
  let q := e.toAdjunction.mapCommRingObjAdjunction
  letI (R : CommRingObjCat C) : IsIso (q.unit.app R) :=
    isIso_of_commRingCarrierIso (q.unit.app R) (h := (e.unitIso.app R.X).isIso_hom)
  letI (S : CommRingObjCat D) : IsIso (q.counit.app S) :=
    isIso_of_commRingCarrierIso (q.counit.app S) (h := (e.counitIso.app S.X).isIso_hom)
  exact q.toEquivalence

end CategoryTheory.Equivalence
