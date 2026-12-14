/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.Functor
public import Mathlib.Algebra.Homology.Opposite
public import Mathlib.CategoryTheory.Limits.Preserves.Opposites

/-!
# Exact target functors and opposite homology

The canonical homology comparison of an exact additive functor commutes with
opposite homology. The square follows from the cycle-class projection and the
opcycle inclusion, preserving both original maps.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits

attribute [local instance] preservesFiniteLimits_op preservesFiniteColimits_op

universe uD vD uE vE

namespace CategoryTheory.ShortComplex

variable {D : Type uD} [Category.{vD} D] [Abelian D]

private theorem cyclesOpIso_hom_op_pOpcycles (S : ShortComplex D) :
    S.cyclesOpIso.hom ≫ S.pOpcycles.op = S.op.iCycles := by
  rw [← S.cyclesOpIso_inv_op_iCycles, Iso.hom_inv_id_assoc]

/-- The opposite homology isomorphism retains the original cycle-class projection. -/
@[reassoc]
theorem homologyπ_homologyOpIso_hom (S : ShortComplex D) :
    S.op.homologyπ ≫ S.homologyOpIso.hom = S.cyclesOpIso.hom ≫ S.homologyι.op := by
  have h : S.op.leftHomologyπ ≫ S.leftHomologyOpIso.hom =
      S.cyclesOpIso.hom ≫ S.rightHomologyι.op :=
    S.rightHomologyData.op.leftHomologyπ_comp_leftHomologyIso_hom
  simpa only [homologyπ, homologyOpIso, homologyι, Iso.trans_hom, Iso.symm_hom,
    Iso.op_hom, CategoryTheory.op_comp, Category.assoc, Iso.hom_inv_id_assoc] using
      congrArg (fun f => f ≫ S.rightHomologyIso.inv.op) h

variable {E : Type uE} [Category.{vE} E] [Abelian E]
  (S : ShortComplex D) (H : D ⥤ E) [H.Additive]
  [PreservesFiniteLimits H] [PreservesFiniteColimits H]

/-- Exact target transport commutes with the opposite cycle-to-opcycle comparison. -/
@[reassoc]
theorem mapCyclesIso_cyclesOpIso_hom :
    (S.op.mapCyclesIso H.op).hom ≫ H.op.map S.cyclesOpIso.hom =
      (S.map H).cyclesOpIso.hom ≫ (S.mapOpcyclesIso H).inv.op := by
  have hp : (S.map H).pOpcycles ≫ (S.mapOpcyclesIso H).hom = H.map S.pOpcycles :=
    (S.rightHomologyData.map H).pOpcycles_comp_opcyclesIso_hom
  have hp' : H.map S.pOpcycles ≫ (S.mapOpcyclesIso H).inv = (S.map H).pOpcycles := by
    rw [← hp, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  apply (cancel_mono (H.map S.pOpcycles).op).1
  calc
    _ = (S.op.map H.op).iCycles := by
      simp only [Category.assoc]
      change (S.op.mapCyclesIso H.op).hom ≫
        (H.op.map S.cyclesOpIso.hom ≫ H.op.map S.pOpcycles.op) = _
      rw [← Functor.map_comp, cyclesOpIso_hom_op_pOpcycles, mapCyclesIso_hom_iCycles]
    _ = _ := by
      symm
      simp only [Category.assoc]
      rw [← CategoryTheory.op_comp, hp']
      exact cyclesOpIso_hom_op_pOpcycles (S.map H)

/-- Exact target transport retains the original inclusion of homology into opcycles. -/
@[reassoc]
theorem mapHomologyIso_hom_homologyι :
    (S.mapHomologyIso H).hom ≫ H.map S.homologyι =
      (S.map H).homologyι ≫ (S.mapOpcyclesIso H).hom := by
  let h := S.homologyData.right
  have eh := h.mapHomologyIso'_eq H
  rw [mapHomologyIso'_eq_mapHomologyIso] at eh
  have hh : (S.mapHomologyIso H).hom =
      (h.map H).homologyIso.hom ≫ H.map h.homologyIso.inv := by
    simpa only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom] using
      congrArg (fun e : (S.map H).homology ≅ H.obj S.homology => e.hom) eh
  have ho : (S.mapOpcyclesIso H).hom =
      (h.map H).opcyclesIso.hom ≫ H.map h.opcyclesIso.inv := by
    simpa only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom] using
      congrArg (fun e : (S.map H).opcycles ≅ H.obj S.opcycles => e.hom)
        (h.mapOpcyclesIso_eq H)
  have hhc : (S.mapHomologyIso H).hom ≫ H.map h.homologyIso.hom =
      (h.map H).homologyIso.hom := by
    rw [hh]
    simp only [Category.assoc, ← Functor.map_comp, Iso.inv_hom_id,
      Functor.map_id, Category.comp_id]
  have hoc : (S.mapOpcyclesIso H).hom ≫ H.map h.opcyclesIso.hom =
      (h.map H).opcyclesIso.hom := by
    rw [ho]
    simp only [Category.assoc, ← Functor.map_comp, Iso.inv_hom_id,
      Functor.map_id, Category.comp_id]
  apply (cancel_mono (H.map h.opcyclesIso.hom)).1
  calc
    _ = (S.mapHomologyIso H).hom ≫ H.map (h.homologyIso.hom ≫ h.ι) := by
      simpa only [Functor.map_comp, Category.assoc] using
        congrArg (fun f => (S.mapHomologyIso H).hom ≫ H.map f)
          h.homologyIso_hom_comp_ι.symm
    _ = (h.map H).homologyIso.hom ≫ H.map h.ι := by
      simpa only [Functor.map_comp, Category.assoc] using
        congrArg (fun f => f ≫ H.map h.ι) hhc
    _ = (S.map H).homologyι ≫ (h.map H).opcyclesIso.hom :=
      (h.map H).homologyIso_hom_comp_ι
    _ = _ := by
      simpa only [Category.assoc] using
        congrArg (fun f => (S.map H).homologyι ≫ f) hoc.symm

/-- The canonical homology comparisons commute with opposite homology under an exact target functor. -/
@[reassoc]
theorem mapHomologyOpIso_hom :
    (S.op.mapHomologyIso H.op).hom ≫ H.op.map S.homologyOpIso.hom =
      (S.map H).homologyOpIso.hom ≫ (S.mapHomologyIso H).inv.op := by
  have hi : H.map S.homologyι ≫ (S.mapOpcyclesIso H).inv =
      (S.mapHomologyIso H).inv ≫ (S.map H).homologyι := by
    calc
      _ = (S.mapHomologyIso H).inv ≫
          ((S.mapHomologyIso H).hom ≫ H.map S.homologyι) ≫
            (S.mapOpcyclesIso H).inv := by
        simp only [Category.assoc, Iso.inv_hom_id_assoc]
      _ = (S.mapHomologyIso H).inv ≫
          ((S.map H).homologyι ≫ (S.mapOpcyclesIso H).hom) ≫
            (S.mapOpcyclesIso H).inv := by
        rw [mapHomologyIso_hom_homologyι S H]
      _ = _ := by simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  apply (cancel_epi (S.map H).op.homologyπ).1
  calc
    _ = (S.op.mapCyclesIso H.op).hom ≫
        H.op.map (S.op.homologyπ ≫ S.homologyOpIso.hom) := by
      simpa only [Functor.map_comp, Category.assoc] using
        congrArg (fun f => f ≫ H.op.map S.homologyOpIso.hom)
          (homologyπ_comp_mapHomologyIso_hom S.op H.op)
    _ = (S.op.mapCyclesIso H.op).hom ≫
        H.op.map (S.cyclesOpIso.hom ≫ S.homologyι.op) := by
      rw [homologyπ_homologyOpIso_hom S]
    _ = (S.map H).cyclesOpIso.hom ≫
        (H.map S.homologyι ≫ (S.mapOpcyclesIso H).inv).op := by
      simpa only [Functor.map_comp, Functor.op_map, Quiver.Hom.unop_op,
        CategoryTheory.op_comp, Category.assoc] using
        congrArg (fun f => f ≫ (H.map S.homologyι).op)
          (mapCyclesIso_cyclesOpIso_hom S H)
    _ = (S.map H).cyclesOpIso.hom ≫ (S.map H).homologyι.op ≫
        (S.mapHomologyIso H).inv.op := by
      rw [hi, CategoryTheory.op_comp]
    _ = _ := by
      exact (homologyπ_homologyOpIso_hom_assoc (S.map H) _).symm

end CategoryTheory.ShortComplex
