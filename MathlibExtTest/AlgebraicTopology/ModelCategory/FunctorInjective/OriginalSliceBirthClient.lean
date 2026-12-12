/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.AlgebraicTopology.ModelCategory.FunctorInjective.OriginalSliceBirth

/-!
# The actual next birth with a noninvertible component

Read the two intersection legs on the original lower-set diagram, and retain the
actual successor and patch maps in the pushout. If one component of the overlap
to BEFORE is invertible but the corresponding patch leg is not, the original
BEFORE-to-AFTER inclusion cannot be invertible.
-/

set_option autoImplicit false

universe w t uD vD uC vC

open CategoryTheory Limits CategoryTheory.SmallObject
open CategoryTheory.SmallObject.DiagramActionCapture
open CategoryTheory.SmallObject.DiagramSliceExhaustion
open CategoryTheory.SmallObject.OriginalTransfiniteSliceFiltration

namespace OriginalSliceBirthClient

variable {D : Type uD} [Category.{vD} D] {C : Type uC} [Category.{vC} C]
  {α : Type t} {cells : α → Arrow C} {F G : D ⥤ C} {f : F ⟶ G}
  {P : D → Type w} [∀ d, PartialOrder (P d)]
  (θ : PointwiseCellTreePresentation (s := cells) f P)
  (L : ∀ d, LowerSetColimitData (θ.component d).tree.diagram)
  (χ : Cardinal.{w}) [Fact χ.IsRegular] [LocallySmall.{w} C] [HasBinaryCoproducts C]
  (hω : Cardinal.aleph0 < χ) (hArrow : HasCardinalLT (Arrow D) χ)
  (good : ∀ d, (θ.component d).tree.IsGood χ)

example (A : OriginalSlice θ L) (seed : Supports (P := P) χ) (a : D)
    (hBefore : IsIso ((nextBirth θ L χ hω hArrow good A seed).intoBefore.toNatTrans.app a))
    (hPatch : ¬ IsIso ((nextBirth θ L χ hω hArrow good A seed).intoPatch.toNatTrans.app a)) :
    let b := nextBirth θ L χ hω hArrow good A seed
    (∀ d : D, seed d ≤ b.patch.supports d) ∧
      (∀ d : D, (b.overlap.supports d).1 = A.supports d ⊓ (b.patch.supports d).1) ∧
      HasCardinalLT b.NewLabels χ ∧
      (∀ d : D, (b.overlapIso d).hom ≫ ((L d).map
        (inf_le_left : A.supports d ⊓ (b.patch.supports d).1 ≤ A.supports d)).right =
          b.intoBefore.toNatTrans.app d) ∧
      (∀ d : D, (b.overlapIso d).hom ≫ ((L d).map
        (inf_le_right : A.supports d ⊓ (b.patch.supports d).1 ≤ (b.patch.supports d).1)).right =
          b.intoPatch.toNatTrans.app d) ∧
      IsPushout b.intoBefore.toNatTrans b.intoPatch.toNatTrans
        b.beforeInclusion.toNatTrans b.patchInclusion.toNatTrans ∧
      (∀ d : D, (b.differenceTree d).hom = b.beforeInclusion.toNatTrans.app d) ∧
      IsIso (b.patchInclusion.toNatTrans.app a) ∧
      ¬ IsIso (b.beforeInclusion.toNatTrans.app a) ∧ ¬ IsIso b.beforeInclusion.toNatTrans := by
  let b := nextBirth θ L χ hω hArrow good A seed
  have square := b.componentIsPushout a
  have patchToAfter : IsIso (b.patchInclusion.toNatTrans.app a) :=
    square.isIso_inr_of_isIso hBefore
  have successorNotIso : ¬ IsIso (b.beforeInclusion.toNatTrans.app a) := by
    intro successorIso
    let _ : IsIso (b.intoBefore.toNatTrans.app a) := hBefore
    let _ : IsIso (b.beforeInclusion.toNatTrans.app a) := successorIso
    let _ : IsIso (b.patchInclusion.toNatTrans.app a) := patchToAfter
    have compositeIso :
        IsIso (b.intoPatch.toNatTrans.app a ≫ b.patchInclusion.toNatTrans.app a) := by
      rw [← square.w]
      infer_instance
    let _ := compositeIso
    exact hPatch (IsIso.of_isIso_comp_right _ (b.patchInclusion.toNatTrans.app a))
  refine ⟨b.seed_le, b.overlap_support, b.newLabels_bound, b.overlap_hom_before,
    b.overlap_hom_patch, b.isPushout, b.differenceTree_hom, patchToAfter, successorNotIso, ?_⟩
  intro iso
  let _ : IsIso b.beforeInclusion.toNatTrans := iso
  apply successorNotIso
  change IsIso (((evaluation D C).obj a).map b.beforeInclusion.toNatTrans)
  infer_instance

end OriginalSliceBirthClient
