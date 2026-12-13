/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.Functor
public import MathlibExt.Algebra.Homology.ShortComplex.OppositeProjection
public import Mathlib.CategoryTheory.Limits.Preserves.Opposites
public import Mathlib.CategoryTheory.Preadditive.Opposite

/-!
# Exact coefficient comparison and opposite homology

For an exact additive coefficient functor, mapping opposite cycles and
taking the opposite of the mapped opcycles give the same comparison through
the original projection. The corresponding homology square follows through
the original cycle-class projection and homology inclusion.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

variable {C D : Type*} [Category* C] [Abelian C] [Category* D] [Abelian D]

/-- Exact coefficient transport preserves homology. -/
local instance coefficient_preservesHomology (T : C ⥤ D) [T.Additive]
    [PreservesFiniteLimits T] [PreservesFiniteColimits T] : T.PreservesHomology :=
  ((Functor.exact_tfae T).out 4 3).mp ⟨inferInstance, inferInstance⟩

/-- Opposite transport converts preserved finite colimits to preserved limits. -/
local instance opposite_preservesFiniteLimits (T : C ⥤ D) [PreservesFiniteColimits T] :
    PreservesFiniteLimits T.op := preservesFiniteLimits_op T

/-- Opposite transport converts preserved finite limits to preserved colimits. -/
local instance opposite_preservesFiniteColimits (T : C ⥤ D) [PreservesFiniteLimits T] :
    PreservesFiniteColimits T.op := preservesFiniteColimits_op T

variable (S : ShortComplex C) (T : C ⥤ D) [T.Additive]
  [PreservesFiniteLimits T] [PreservesFiniteColimits T]

/-- The original opcycle projection is the mapped projection through the
inverse canonical coefficient comparison. -/
@[reassoc]
theorem mapOpcyclesIso_inv_projection :
    T.map S.pOpcycles ≫ (S.mapOpcyclesIso T).inv = (S.map T).pOpcycles :=
  (S.rightHomologyData.map T).p_comp_opcyclesIso_inv

/-- The mapped opcycle projection factors through the forward comparison. -/
@[reassoc]
theorem mapOpcyclesIso_projection :
    (S.map T).pOpcycles ≫ (S.mapOpcyclesIso T).hom = T.map S.pOpcycles :=
  (S.rightHomologyData.map T).pOpcycles_comp_opcyclesIso_hom

/-- The homology coefficient comparison carries the original homology
inclusion to the mapped inclusion through the opcycle comparison. -/
@[reassoc]
theorem mapHomologyIso_hom_inclusion :
    (S.mapHomologyIso T).hom ≫ T.map S.homologyι =
      (S.map T).homologyι ≫ (S.mapOpcyclesIso T).hom := by
  apply (cancel_epi (S.map T).homologyπ).1
  calc
    (S.map T).homologyπ ≫ ((S.mapHomologyIso T).hom ≫ T.map S.homologyι) =
        ((S.mapCyclesIso T).hom ≫ T.map S.homologyπ) ≫ T.map S.homologyι := by
      rw [← Category.assoc, S.homologyπ_comp_mapHomologyIso_hom T]
    _ = (S.mapCyclesIso T).hom ≫ T.map (S.homologyπ ≫ S.homologyι) := by
      rw [Category.assoc, ← T.map_comp]
    _ = (S.mapCyclesIso T).hom ≫ (T.map S.iCycles ≫ T.map S.pOpcycles) := by
      rw [homology_π_ι, T.map_comp]
    _ = (S.map T).iCycles ≫ T.map S.pOpcycles := by
      rw [← Category.assoc, S.mapCyclesIso_hom_iCycles T]
    _ = ((S.map T).iCycles ≫ (S.map T).pOpcycles) ≫ (S.mapOpcyclesIso T).hom := by
      rw [Category.assoc, mapOpcyclesIso_projection]
    _ = (S.map T).homologyπ ≫ ((S.map T).homologyι ≫ (S.mapOpcyclesIso T).hom) := by
      rw [← homology_π_ι, Category.assoc]

/-- The inverse coefficient comparison preserves the same original homology
inclusion through the inverse opcycle comparison. -/
@[reassoc]
theorem mapHomologyIso_inv_inclusion :
    (S.mapHomologyIso T).inv ≫ (S.map T).homologyι =
      T.map S.homologyι ≫ (S.mapOpcyclesIso T).inv := by
  have h := congrArg
    (fun f => (S.mapHomologyIso T).inv ≫ f ≫ (S.mapOpcyclesIso T).inv)
    (mapHomologyIso_hom_inclusion S T)
  simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id] using h.symm

/-- Opposite cycles commute with exact coefficient transport through the
opposite of the original opcycle comparison. -/
@[reassoc]
theorem mapCyclesIso_op_comparison :
    (S.op.mapCyclesIso T.op).hom ≫ T.op.map S.cyclesOpIso.hom =
      (S.map T).cyclesOpIso.hom ≫ (S.mapOpcyclesIso T).inv.op := by
  haveI : Epi (T.map S.pOpcycles) := by
    rw [← mapOpcyclesIso_projection S T]
    infer_instance
  have hc : S.cyclesOpIso.hom ≫ S.pOpcycles.op = S.op.iCycles := by
    rw [← S.cyclesOpIso_inv_op_iCycles, Iso.hom_inv_id_assoc]
  have hc' : (S.map T).cyclesOpIso.hom ≫ (S.map T).pOpcycles.op = (S.map T).op.iCycles := by
    rw [← (S.map T).cyclesOpIso_inv_op_iCycles, Iso.hom_inv_id_assoc]
  apply (cancel_mono (T.map S.pOpcycles).op).1
  calc
    ((S.op.mapCyclesIso T.op).hom ≫ T.op.map S.cyclesOpIso.hom) ≫
        (T.map S.pOpcycles).op =
      (S.op.mapCyclesIso T.op).hom ≫ T.op.map (S.cyclesOpIso.hom ≫ S.pOpcycles.op) := by
      rw [Category.assoc, ← T.op.map_comp]
    _ = (S.op.map T.op).iCycles := by
      rw [hc, S.op.mapCyclesIso_hom_iCycles T.op]
    _ = (S.map T).op.iCycles := rfl
    _ = (S.map T).cyclesOpIso.hom ≫ (S.map T).pOpcycles.op := hc'.symm
    _ = ((S.map T).cyclesOpIso.hom ≫ (S.mapOpcyclesIso T).inv.op) ≫
        (T.map S.pOpcycles).op := by
      rw [Category.assoc, ← op_comp, mapOpcyclesIso_inv_projection]

/-- The canonical opposite-homology comparison commutes with exact coefficient
transport. Both routes retain the original projection and inclusion. -/
@[reassoc]
theorem mapHomologyIso_op_comparison :
    (S.op.mapHomologyIso T.op).hom ≫ T.op.map S.homologyOpIso.hom =
      (S.map T).homologyOpIso.hom ≫ (S.mapHomologyIso T).inv.op := by
  have hi : (S.map T).homologyι.op ≫ (S.mapHomologyIso T).inv.op =
      (S.mapOpcyclesIso T).inv.op ≫ (T.map S.homologyι).op := by
    simpa only [op_comp] using congrArg Quiver.Hom.op (mapHomologyIso_inv_inclusion S T)
  apply (cancel_epi (S.op.map T.op).homologyπ).1
  calc
    (S.op.map T.op).homologyπ ≫
        ((S.op.mapHomologyIso T.op).hom ≫ T.op.map S.homologyOpIso.hom) =
      ((S.op.mapCyclesIso T.op).hom ≫ T.op.map S.op.homologyπ) ≫
        T.op.map S.homologyOpIso.hom := by
      rw [← Category.assoc, S.op.homologyπ_comp_mapHomologyIso_hom T.op]
    _ = (S.op.mapCyclesIso T.op).hom ≫
        T.op.map (S.op.homologyπ ≫ S.homologyOpIso.hom) := by
      rw [Category.assoc, ← T.op.map_comp]
    _ = ((S.op.mapCyclesIso T.op).hom ≫ T.op.map S.cyclesOpIso.hom) ≫
        (T.map S.homologyι).op := by
      rw [homologyOpIso_π, T.op.map_comp, ← Category.assoc]
    _ = ((S.map T).cyclesOpIso.hom ≫ (S.mapOpcyclesIso T).inv.op) ≫
        (T.map S.homologyι).op := by
      rw [mapCyclesIso_op_comparison]
    _ = (S.map T).cyclesOpIso.hom ≫
        ((S.map T).homologyι.op ≫ (S.mapHomologyIso T).inv.op) := by
      rw [Category.assoc, ← hi]
    _ = (S.op.map T.op).homologyπ ≫
        ((S.map T).homologyOpIso.hom ≫ (S.mapHomologyIso T).inv.op) := by
      rw [← Category.assoc, ← homologyOpIso_π, Category.assoc]

end CategoryTheory.ShortComplex
