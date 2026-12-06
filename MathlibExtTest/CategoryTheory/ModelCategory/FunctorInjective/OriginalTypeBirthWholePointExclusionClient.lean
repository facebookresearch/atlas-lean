/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExtTest.CategoryTheory.ModelCategory.FunctorInjective.OriginalTypeBirthPointExclusionClient

/-!
# Patch non-surjectivity and whole descent at an original Type-valued birth

The original AFTER image of a BEFORE point without an overlap preimage is
omitted by the patch map. A whole cofan whose two observed legs are the same
Boolean maps has the same descender after evaluation and observation. The
comparison does not require those Boolean maps to be a constant natural cofan.
-/

set_option autoImplicit false

universe w t uD vD

open CategoryTheory Limits
open CategoryTheory.SmallObject
open CategoryTheory.SmallObject.DiagramActionCapture
open CategoryTheory.SmallObject.DiagramSliceExhaustion
open CategoryTheory.SmallObject.OriginalTransfiniteSliceFiltration (nextBirth)
open OriginalTypeBirthPointExclusionClient (nextBirth_before_point_excluded_from_patch)

namespace OriginalTypeBirthWholePointExclusionClient

private noncomputable def markPoint {X : Type} (x : X) : X ⟶ Bool := by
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

/-- The omitted AFTER point and the two observed whole legs use the same birth square. -/
theorem patch_not_surjective_and_whole_readback
    (U : OriginalSlice θ L) (seed : Supports (P := P) χ) (d : D) (x : U.toFunctor.obj d) :
    let E := nextBirth θ L χ hω hArrow good U seed
    let Pₑ := (OriginalSlice.ofBounded χ E.patch).toFunctor
    let i := E.intoBefore.toNatTrans
    let p := E.intoPatch.toNatTrans
    let k := E.beforeInclusion.toNatTrans
    let j := E.patchInclusion.toNatTrans
    let mark := markPoint x
    let blank := TypeCat.ofHom (fun _ : Pₑ.obj d => false)
    (¬ ∃ y : (OriginalSlice.ofBounded χ E.overlap).toFunctor.obj d, i.app d y = x) →
      (¬ ∃ y : Pₑ.obj d, j.app d y = k.app d x) ∧
      (¬ Function.Surjective (fun y : Pₑ.obj d => j.app d y)) ∧
      ∀ (Q : D ⥤ Type) (l : U.toFunctor ⟶ Q) (r : Pₑ ⟶ Q)
        (hWhole : i ≫ l = p ≫ r) (observe : Q.obj d ⟶ Bool),
        l.app d ≫ observe = mark →
        r.app d ≫ observe = blank →
        ∃ hScalar : i.app d ≫ mark = p.app d ≫ blank,
          let z := E.isPushout.desc l r hWhole
          let q := (E.componentIsPushout d).desc mark blank hScalar
          k.app d ≫ (z.app d ≫ observe) = mark ∧
          j.app d ≫ (z.app d ≫ observe) = blank ∧
          z.app d ≫ observe = q := by
  let E := nextBirth θ L χ hω hArrow good U seed
  let Pₑ := (OriginalSlice.ofBounded χ E.patch).toFunctor
  let i := E.intoBefore.toNatTrans
  let p := E.intoPatch.toNatTrans
  let k := E.beforeInclusion.toNatTrans
  let j := E.patchInclusion.toNatTrans
  let mark := markPoint x
  let blank := TypeCat.ofHom (fun _ : Pₑ.obj d => false)
  let square := E.componentIsPushout d
  refine fun noPreimage => ?_
  have exclusion :
      ∃ hScalar : i.app d ≫ mark = p.app d ≫ blank,
        let q := square.desc mark blank hScalar
        k.app d ≫ q = mark ∧ j.app d ≫ q = blank ∧ q (k.app d x) = true ∧
        ∀ y : Pₑ.obj d, q (j.app d y) = false ∧ j.app d y ≠ k.app d x :=
    nextBirth_before_point_excluded_from_patch
      (θ := θ) (L := L) (χ := χ) (hω := hω) (hArrow := hArrow) (good := good)
      U seed d x noPreimage
  obtain ⟨hScalar, hLeft, hRight, _, hMiss⟩ := exclusion
  have omitted : ¬ ∃ y : Pₑ.obj d, j.app d y = k.app d x := by
    rintro ⟨y, hy⟩
    exact (hMiss y).2 hy
  refine ⟨omitted, fun onto => omitted (onto (k.app d x)), ?_⟩
  intro Q l r hWhole observe leftRead rightRead
  let z := E.isPushout.desc l r hWhole
  let q := square.desc mark blank hScalar
  have hWholeLeft : k ≫ z = l := E.isPushout.inl_desc l r hWhole
  have hWholeRight : j ≫ z = r := E.isPushout.inr_desc l r hWhole
  have leftEval : k.app d ≫ z.app d = l.app d := NatTrans.congr_app hWholeLeft d
  have rightEval : j.app d ≫ z.app d = r.app d := NatTrans.congr_app hWholeRight d
  have leftObserved : k.app d ≫ (z.app d ≫ observe) = mark :=
    (Category.assoc _ _ _).symm.trans ((congrArg (fun a => a ≫ observe) leftEval).trans leftRead)
  have rightObserved : j.app d ≫ (z.app d ≫ observe) = blank :=
    (Category.assoc _ _ _).symm.trans ((congrArg (fun a => a ≫ observe) rightEval).trans rightRead)
  have hComparison : z.app d ≫ observe = q :=
    square.hom_ext (leftObserved.trans hLeft.symm) (rightObserved.trans hRight.symm)
  exact ⟨hScalar, leftObserved, rightObserved, hComparison⟩

end OriginalTypeBirthWholePointExclusionClient
