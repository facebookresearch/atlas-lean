/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.OppositeProjection

/-!
# Opposite comparison for chosen right-homology data

The opposite of an original right-homology datum is a left-homology datum
for the opposite complex. Its homology comparison is the canonical opposite
comparison followed by the opposite inverse original datum comparison.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

variable {C : Type*} [Category* C] [HasZeroMorphisms C]
  {S : ShortComplex C} [S.HasHomology]

/-- Opposite chosen right-homology cycles compare through the original
opcycle comparison and the canonical opposite-cycle comparison. -/
@[reassoc]
theorem RightHomologyData.op_cyclesIso_hom (h : S.RightHomologyData) :
    h.op.cyclesIso.hom = S.cyclesOpIso.hom ≫ h.opcyclesIso.inv.op := by
  apply (cancel_mono h.p.op).1
  rw [h.op.cyclesIso_hom_comp_i, Category.assoc, ← op_comp,
    h.p_comp_opcyclesIso_inv]
  rw [← S.cyclesOpIso_inv_op_iCycles, Iso.hom_inv_id_assoc]

/-- Opposite chosen right-homology data retain their original homology
comparison through the canonical opposite homology isomorphism. -/
@[reassoc]
theorem RightHomologyData.op_homologyIso_hom (h : S.RightHomologyData) :
    h.op.homologyIso.hom = S.homologyOpIso.hom ≫ h.homologyIso.inv.op := by
  apply (cancel_epi S.op.homologyπ).1
  rw [h.op.homologyπ_comp_homologyIso_hom,
    ← Category.assoc, S.homologyOpIso_π, Category.assoc, ← op_comp,
    h.homologyIso_inv_comp_homologyι, op_comp,
    ← Category.assoc, h.op_cyclesIso_hom]

end CategoryTheory.ShortComplex
