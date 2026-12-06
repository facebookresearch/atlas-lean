/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.AlgebraicTopology.ModelCategory.FunctorInjective.OriginalSliceContinuousHistory

/-!
# A noninvertible birth in the actual continuous history

The hypotheses are on two overlap legs of the birth chosen at a history label.
The original BEFORE and AFTER comparisons take that whole birth to the literal
successor map of the continuous diagram.
-/

set_option autoImplicit false

universe w t uD vD uC vC

open CategoryTheory Limits CategoryTheory.SmallObject
open CategoryTheory.SmallObject.DiagramActionCapture
open CategoryTheory.SmallObject.CompactRootBaseChange
open CategoryTheory.SmallObject.OriginalTransfiniteSliceFiltration

namespace OriginalSliceContinuousHistoryClient

attribute [local instance] constructionIndexWellFounded constructionIndexSuccOrder

variable {D : Type uD} [Category.{vD} D] {C : Type uC} [Category.{vC} C]
  {α : Type t} {cells : α → Arrow C} {F G : D ⥤ C} {f : F ⟶ G}
  {P : D → Type w} [∀ d, PartialOrder (P d)]
  (θ : PointwiseCellTreePresentation (s := cells) f P)
  (L : ∀ d, LowerSetColimitData (θ.component d).tree.diagram)
  (χ : Cardinal.{w}) [Fact χ.IsRegular] [LocallySmall.{w} C] [HasBinaryCoproducts C]
  (hω : Cardinal.aleph0 < χ) (hArrow : HasCardinalLT (Arrow D) χ)
  (good : ∀ d, (θ.component d).tree.IsGood χ)

local notation "BirthAt" => birth θ L χ hω hArrow good
local notation "Chart" => continuousBirthArrowIso θ L χ hω hArrow good

example (p : HistoryIndex (P := P)) (a : D)
    (hBefore : IsIso ((BirthAt p).intoBefore.toNatTrans.app a))
    (hPatch : ¬ IsIso ((BirthAt p).intoPatch.toNatTrans.app a)) :
    let b := BirthAt p
    let γ := constructionLabel p
    let T := continuousPresentation θ L χ hω hArrow good
    let successor := T.F.map (homOfLE (Order.le_succ γ))
    let e := Chart p
    e.hom.left = ((Under.forget F).mapIso
      (continuousBirthSourceIsoUnder θ L χ hω hArrow good p)).hom ∧
    e.hom.right = ((Under.forget F).mapIso
      (continuousBirthTargetIsoUnder θ L χ hω hArrow good p)).hom ∧
    e.hom.left ≫ b.beforeInclusion.toNatTrans = successor ≫ e.hom.right ∧
    ¬ IsIso b.beforeInclusion.toNatTrans ∧ ¬ IsIso successor := by
  let b := BirthAt p
  have square := b.componentIsPushout a
  let _ : IsIso (b.patchInclusion.toNatTrans.app a) := square.isIso_inr_of_isIso hBefore
  have nonisoComponent : ¬ IsIso (b.beforeInclusion.toNatTrans.app a) := by
    intro h
    let _ : IsIso (b.beforeInclusion.toNatTrans.app a) := h
    let _ : IsIso (b.intoBefore.toNatTrans.app a) := hBefore
    let _ : IsIso (b.intoPatch.toNatTrans.app a ≫ b.patchInclusion.toNatTrans.app a) := by
      rw [← square.w]
      infer_instance
    exact hPatch (IsIso.of_isIso_comp_right _ (b.patchInclusion.toNatTrans.app a))
  have nonisoBirth : ¬ IsIso b.beforeInclusion.toNatTrans := by
    intro h
    let _ : IsIso b.beforeInclusion.toNatTrans := h
    apply nonisoComponent
    change IsIso (((evaluation D C).obj a).map b.beforeInclusion.toNatTrans)
    infer_instance
  refine ⟨rfl, rfl, (Chart p).hom.w, nonisoBirth, ?_⟩
  intro h
  exact nonisoBirth ((Arrow.isIso_iff_isIso_of_isIso (Chart p).hom).mp h)

end OriginalSliceContinuousHistoryClient
