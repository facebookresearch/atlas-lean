/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.Homology

/-!
# Cycle projections and homology inclusions under opposite

The canonical opposite-homology comparison exchanges the original
cycle-class projection and homology inclusion through the canonical opposite
cycle and opcycle isomorphisms.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

attribute [local implicit_reducible] CategoryTheory.ShortComplex.cycles
  CategoryTheory.ShortComplex.opcycles CategoryTheory.ShortComplex.leftHomology
  CategoryTheory.ShortComplex.rightHomology

namespace CategoryTheory.ShortComplex

variable {C : Type*} [Category* C] [HasZeroMorphisms C]
  (S : ShortComplex C) [S.HasHomology]

/-- The opposite cycle-class projection becomes the opposite original
homology inclusion through the canonical cycle and homology comparisons. -/
@[reassoc]
theorem homologyOpIso_π :
    S.op.homologyπ ≫ S.homologyOpIso.hom =
      S.cyclesOpIso.hom ≫ S.homologyι.op := by
  have h := S.rightHomologyData.op.homologyπ_comp_homologyIso_hom
  change S.op.homologyπ ≫
      (S.op.leftHomologyIso.inv ≫ S.leftHomologyOpIso.hom) =
    S.cyclesOpIso.hom ≫ S.rightHomologyι.op at h
  change S.op.homologyπ ≫
      (S.op.leftHomologyIso.inv ≫ S.leftHomologyOpIso.hom ≫
        S.rightHomologyIso.inv.op) =
    S.cyclesOpIso.hom ≫ (S.rightHomologyIso.inv ≫ S.rightHomologyι).op
  simpa only [Category.assoc, op_comp] using
    congrArg (fun f => f ≫ S.rightHomologyIso.inv.op) h

/-- The opposite homology inclusion becomes the opposite original
cycle-class projection through the same canonical comparisons. -/
@[reassoc]
theorem homologyOpIso_ι :
    S.homologyOpIso.hom ≫ S.homologyπ.op =
      S.op.homologyι ≫ S.opcyclesOpIso.hom := by
  have hc : S.cyclesOpIso.hom ≫ S.pOpcycles.op = S.op.iCycles := by
    rw [← S.cyclesOpIso_inv_op_iCycles, Iso.hom_inv_id_assoc]
  apply (cancel_epi S.op.homologyπ).1
  calc
    S.op.homologyπ ≫ S.homologyOpIso.hom ≫ S.homologyπ.op =
        S.cyclesOpIso.hom ≫ S.homologyι.op ≫ S.homologyπ.op := by
      rw [← Category.assoc, homologyOpIso_π, Category.assoc]
    _ = S.cyclesOpIso.hom ≫ S.pOpcycles.op ≫ S.iCycles.op := by
      rw [← op_comp, homology_π_ι, op_comp]
    _ = S.op.iCycles ≫ S.iCycles.op := by rw [← Category.assoc, hc]
    _ = S.op.homologyπ ≫ S.op.homologyι ≫ S.opcyclesOpIso.hom := by
      rw [← Category.assoc, homology_π_ι, Category.assoc, op_pOpcycles_opcyclesOpIso_hom]

end CategoryTheory.ShortComplex
