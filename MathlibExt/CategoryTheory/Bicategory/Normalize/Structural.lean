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

public import Mathlib.CategoryTheory.Bicategory.Basic

/-!
# Normalize.Structural — bounded reassociation and whiskered-iso cancellation

Small structural stages for bicategories, not deciding arbitrary coherence.

* `bicat_reassoc` — moves associators right through whiskered 2-cells via
  deterministic `simp only`; no `interchange`, no `map₂` folding, no `whisker_exchange`.
* `bicat_reassoc_exchange` — plus orienting `whisker_exchange` left→right.
* `fold_whiskered_iso_pairs` — re-forms one layer under whiskering and cancels
  inverse pairs; omits right-associated lemmas.
* `cancel_whiskered_iso_pairs` — re-forms composites under whiskering and cancels
  explicit `Iso.hom`/`inv` pairs with four bounded passes; leaves `map₂`.

Separation preserved: reassociation, optional exchange normal form, one-layer
fold/cancel, exactly four passes. No unbounded `repeat` and no broadened simp set
without failing regression.
-/

open CategoryTheory CategoryTheory.Bicategory

/-- Move associators to the right through whiskered 2-cells.

This is a deterministic `simp only` stage; it does not use interchange and
does not fold pseudofunctor `map₂` composites. It does **not** include
`whisker_exchange`, so the relative order of generators on the same shape is
preserved. -/
macro "bicat_reassoc" : tactic =>
  `(tactic| simp only [Category.assoc, Bicategory.comp_whiskerRight,
      Bicategory.whiskerLeft_comp,
      ← Bicategory.associator_naturality_left,
      ← Bicategory.associator_naturality_left_assoc,
      ← Bicategory.associator_inv_naturality_left,
      ← Bicategory.associator_inv_naturality_left_assoc,
      ← Bicategory.associator_naturality_middle,
      ← Bicategory.associator_naturality_middle_assoc,
      ← Bicategory.associator_inv_naturality_middle,
      ← Bicategory.associator_inv_naturality_middle_assoc,
      ← Bicategory.associator_naturality_right,
      ← Bicategory.associator_naturality_right_assoc,
      ← Bicategory.associator_inv_naturality_right,
      ← Bicategory.associator_inv_naturality_right_assoc,
      ← Bicategory.leftUnitor_naturality,
      ← Bicategory.leftUnitor_naturality_assoc,
      ← Bicategory.leftUnitor_inv_naturality,
      ← Bicategory.leftUnitor_inv_naturality_assoc,
      ← Bicategory.rightUnitor_naturality,
      ← Bicategory.rightUnitor_naturality_assoc,
      ← Bicategory.rightUnitor_inv_naturality,
      ← Bicategory.rightUnitor_inv_naturality_assoc])

/-- `bicat_reassoc`, also orienting `whisker_exchange` from left-then-right to
right-then-left. Use this only when that generator order is the intended normal
form. -/
macro "bicat_reassoc_exchange" : tactic =>
  `(tactic| simp only [Category.assoc, Bicategory.comp_whiskerRight,
      Bicategory.whiskerLeft_comp,
      ← Bicategory.associator_naturality_left,
      ← Bicategory.associator_naturality_left_assoc,
      ← Bicategory.associator_inv_naturality_left,
      ← Bicategory.associator_inv_naturality_left_assoc,
      ← Bicategory.associator_naturality_middle,
      ← Bicategory.associator_naturality_middle_assoc,
      ← Bicategory.associator_inv_naturality_middle,
      ← Bicategory.associator_inv_naturality_middle_assoc,
      ← Bicategory.associator_naturality_right,
      ← Bicategory.associator_naturality_right_assoc,
      ← Bicategory.associator_inv_naturality_right,
      ← Bicategory.associator_inv_naturality_right_assoc,
      ← Bicategory.leftUnitor_naturality,
      ← Bicategory.leftUnitor_naturality_assoc,
      ← Bicategory.leftUnitor_inv_naturality,
      ← Bicategory.leftUnitor_inv_naturality_assoc,
      ← Bicategory.rightUnitor_naturality,
      ← Bicategory.rightUnitor_naturality_assoc,
      ← Bicategory.rightUnitor_inv_naturality,
      ← Bicategory.rightUnitor_inv_naturality_assoc,
      Bicategory.whisker_exchange, Bicategory.whisker_exchange_assoc])

/-- Re-form one layer of composites under whiskering and cancel inverse pairs
exposed by that fold.

This deliberately omits the right-associated cancellation lemmas
`Iso.inv_hom_id_assoc` / `Iso.hom_inv_id_assoc`; it is useful as a stable
intermediate stage before another reassociation pass. -/
macro "fold_whiskered_iso_pairs" : tactic =>
  `(tactic| simp only [← Bicategory.whiskerLeft_comp, ← Bicategory.comp_whiskerRight,
      ← Bicategory.whiskerLeft_comp_assoc, ← Bicategory.comp_whiskerRight_assoc,
      Iso.inv_hom_id, Iso.hom_inv_id,
      Bicategory.whiskerLeft_id, Bicategory.id_whiskerRight,
      Category.id_comp, Category.comp_id])

/-- Re-form composites under whiskering and cancel explicit inverse pairs.

Four passes are enough for the nested whiskering depths in the production
consumers and, unlike an unbounded `repeat`, make termination independent of
future simp lemmas. Pseudofunctor `map₂` composites are left untouched.

Implementation: `iterate 4` with two bounded `simp only` stages; exactly four
passes, no unbounded `repeat`. -/
macro "cancel_whiskered_iso_pairs" : tactic =>
  `(tactic| iterate 4
      try fold_whiskered_iso_pairs
      try simp only [Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc,
        Iso.inv_hom_id, Iso.hom_inv_id,
        Bicategory.whiskerLeft_id, Bicategory.id_whiskerRight,
        Category.id_comp, Category.comp_id])
