/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import Mathlib.CategoryTheory.Types.Basic
import MathlibExt.AlgebraicTopology.ModelCategory.FunctorInjective.OriginalSliceBirth

/-!
# A BEFORE point outside the overlap stays outside the patch image

For the actual Type-valued birth, mark the given BEFORE point by `true` and
use the constant `false` map on the patch. The lack of an overlap preimage
makes the maps compatible. The descender of the original component pushout
retains both cofan maps, and hence separates the point from every patch image.
-/

set_option autoImplicit false

universe w t uD vD

open CategoryTheory Limits
open CategoryTheory.SmallObject
open CategoryTheory.SmallObject.DiagramActionCapture
open CategoryTheory.SmallObject.DiagramSliceExhaustion
open CategoryTheory.SmallObject.OriginalTransfiniteSliceFiltration (nextBirth)

namespace OriginalTypeBirthPointExclusionClient

private noncomputable def pointMark {X : Type} (x : X) : X ⟶ Bool := by
  classical
  exact TypeCat.ofHom (fun y => if y = x then true else false)

variable {D : Type uD} [Category.{vD} D]
  {α : Type t} {cells : α → Arrow (Type)} {F G : D ⥤ Type} {f : F ⟶ G}
  {P : D → Type w} [∀ d, PartialOrder (P d)]
  (θ : PointwiseCellTreePresentation (s := cells) f P)
  (L : ∀ d, LowerSetColimitData (θ.component d).tree.diagram)
  (χ : Cardinal.{w}) [Fact χ.IsRegular] [LocallySmall.{w} (Type)]
  (hω : Cardinal.aleph0 < χ) (hArrow : HasCardinalLT (Arrow D) χ)
  (good : ∀ d, (θ.component d).tree.IsGood χ)

/-- The actual birth descender separates the given BEFORE point from the whole patch image. -/
theorem nextBirth_before_point_excluded_from_patch
    (U : OriginalSlice θ L) (seed : Supports (P := P) χ) (d : D) (x : U.toFunctor.obj d) :
    let E := nextBirth θ L χ hω hArrow good U seed
    let i := E.intoBefore.toNatTrans.app d
    let p := E.intoPatch.toNatTrans.app d
    let k := E.beforeInclusion.toNatTrans.app d
    let j := E.patchInclusion.toNatTrans.app d
    let onBefore := pointMark x
    let onPatch := TypeCat.ofHom (fun _ : (OriginalSlice.ofBounded χ E.patch).toFunctor.obj d =>
      false)
    (¬ ∃ y : (OriginalSlice.ofBounded χ E.overlap).toFunctor.obj d, i y = x) →
      ∃ h : i ≫ onBefore = p ≫ onPatch,
        let q := (E.componentIsPushout d).desc onBefore onPatch h
        k ≫ q = onBefore ∧ j ≫ q = onPatch ∧ q (k x) = true ∧
        ∀ z : (OriginalSlice.ofBounded χ E.patch).toFunctor.obj d,
          q (j z) = false ∧ j z ≠ k x := by
  let E := nextBirth θ L χ hω hArrow good U seed
  let i := E.intoBefore.toNatTrans.app d
  let p := E.intoPatch.toNatTrans.app d
  let k := E.beforeInclusion.toNatTrans.app d
  let j := E.patchInclusion.toNatTrans.app d
  let onBefore := pointMark x
  let onPatch := TypeCat.ofHom (fun _ : (OriginalSlice.ofBounded χ E.patch).toFunctor.obj d =>
    false)
  refine fun noPreimage => ?_
  have h : i ≫ onBefore = p ≫ onPatch := by
    apply ConcreteCategory.hom_ext
    intro y
    have hy : i y ≠ x := fun eq => noPreimage ⟨y, eq⟩
    change (pointMark x) (i y) = false
    simp [pointMark, hy]
  let square := E.componentIsPushout d
  let q := square.desc onBefore onPatch h
  have hBefore : k ≫ q = onBefore := square.inl_desc onBefore onPatch h
  have hPatch : j ≫ q = onPatch := square.inr_desc onBefore onPatch h
  have hit : q (k x) = true := calc
    _ = (pointMark x) x := congrArg (fun m : U.toFunctor.obj d ⟶ Bool => m x) hBefore
    _ = true := by simp [pointMark]
  refine ⟨h, hBefore, hPatch, hit, ?_⟩
  intro z
  have miss : q (j z) = false :=
    congrArg (fun m : (OriginalSlice.ofBounded χ E.patch).toFunctor.obj d ⟶ Bool => m z) hPatch
  refine ⟨miss, ?_⟩
  intro eq
  have heval : q (j z) = q (k x) := congrArg (fun y : E.after.toFunctor.obj d => q y) eq
  exact Bool.false_ne_true (miss.symm.trans (heval.trans hit))

end OriginalTypeBirthPointExclusionClient
