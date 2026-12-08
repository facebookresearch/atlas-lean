/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology

/-!
# Cycle projections under the native left-homology comparison

Preservation of left homology suffices for the canonical comparison to
commute with the actual cycle projection. These equations retain the
native choices of cycles and homology and do not require right-homology
preservation.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u₁ v₁ u₂ v₂

namespace CategoryTheory.ShortComplex

variable {C : Type u₁} [Category.{v₁} C] [HasZeroMorphisms C]
  {D : Type u₂} [Category.{v₂} D] [HasZeroMorphisms D]
  (S : ShortComplex C) (F : C ⥤ D) [F.PreservesZeroMorphisms]
  [S.HasHomology] [(S.map F).HasHomology] [F.PreservesLeftHomologyOf S]

/-- The native homology comparison carries the actual mapped cycle projection to its image. -/
@[reassoc]
theorem mapHomologyIso_homologyπ :
    (S.map F).homologyπ ≫ (S.mapHomologyIso F).hom =
      (S.mapCyclesIso F).hom ≫ F.map S.homologyπ := by
  let h := S.homologyData.left
  rw [h.mapHomologyIso_eq F, h.mapCyclesIso_eq F]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc]
  rw [(h.map F).homologyπ_comp_homologyIso_hom_assoc]
  change (h.map F).cyclesIso.hom ≫ F.map h.π ≫ F.map h.homologyIso.inv = _
  rw [← F.map_comp, h.π_comp_homologyIso_inv, F.map_comp]

/-- The inverse comparison represents a mapped homology class by the actual mapped cycles. -/
@[reassoc]
theorem mapCyclesIso_inv_homologyπ :
    (S.mapCyclesIso F).inv ≫ (S.map F).homologyπ =
      F.map S.homologyπ ≫ (S.mapHomologyIso F).inv := by
  apply (cancel_mono (S.mapHomologyIso F).hom).mp
  simp only [Category.assoc, mapHomologyIso_homologyπ, Iso.inv_hom_id_assoc,
    Iso.inv_hom_id, Category.comp_id]

end CategoryTheory.ShortComplex
