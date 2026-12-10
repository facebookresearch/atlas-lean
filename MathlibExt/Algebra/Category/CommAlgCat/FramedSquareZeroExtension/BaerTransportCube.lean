/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.BaerPullbackNaturality
public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.PullbackPushout

/-!
# The actual base-coefficient Baer transport cube

The canonical comparisons for Baer addition, coefficient pushout and base
pullback form a commuting cube of actual framed algebra maps. Both routes
send the original common-projection fiber to the same coefficient-pushed
quotient and retain the same new base coordinate.

Every face uses the actual universal or compatible-pair map. The algebra
map and coefficient map are arbitrary, and the coefficient module may be
nonflat. No comparison isomorphism is supplied as an assumption.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory
open scoped ModuleCat.Algebra

universe v u

namespace CommAlgCat.FramedSquareZeroExtension

variable {k : Type v} [CommRing k] {S S' : CommAlgCat.{u} k}
  {M N : ModuleCat.{u} ↥S}

/-- The actual compatible-pair coefficient comparison retains each original canonical image. -/
@[simp]
theorem basePullbackPushoutHom_inl_val (e : FramedSquareZeroExtension S M) (a : S' ⟶ S)
    (α : M.carrier →ₗ[↥S] N.carrier) (x : ↥(e.basePullback a).E) :
    ((e.basePullbackPushoutHom a α).hom.hom
      (((e.basePullback a).pushoutRelativeHom
        ((ModuleCat.restrictScalars a.hom.toRingHom).map
          (ModuleCat.ofHom (X := M) (Y := N) α)).hom).hom.hom x)).val =
      ((e.pushoutRelativeHom α).hom.hom x.val.1, x.val.2) := by
  have h := congrArg (fun f : (e.basePullback a).E ⟶ (e.pushout α).basePullbackRing a =>
    f.hom x) ((e.basePullback a).pushoutDesc_comp_hom
      ((ModuleCat.restrictScalars a.hom.toRingHom).map
        (ModuleCat.ofHom (X := M) (Y := N) α)).hom (e.basePullbackPushoutRelativeHom a α))
  calc
    _ = ((e.basePullbackPushoutInl a α).hom x).val := congrArg Subtype.val h
    _ = _ := e.basePullbackPushoutInl_val a α x

section Cube

variable (e₁ e₂ : FramedSquareZeroExtension S M) (a : S' ⟶ S)
  (α : M.carrier →ₗ[↥S] N.carrier)

local notation "αᵣ" =>
  ((ModuleCat.restrictScalars a.hom.toRingHom).map (ModuleCat.ofHom (X := M) (Y := N) α)).hom

/-- Baer addition, actual coefficient pushout and actual algebra pullback form a commuting cube. -/
theorem baerBaseCoefficientCube :
    (pushoutFunctor αᵣ).map (basePullbackBaerHom e₁ e₂ a) ≫
        (e₁.baerSumRep e₂).basePullbackPushoutHom a α ≫
        (basePullbackFunctor a).map (baerPushoutHom e₁ e₂ α) =
      baerPushoutHom (e₁.basePullback a) (e₂.basePullback a) αᵣ ≫
        Hom.baerSumMap (e₁.basePullbackPushoutHom a α) (e₂.basePullbackPushoutHom a α) ≫
        basePullbackBaerHom (e₁.pushout α) (e₂.pushout α) a := by
  apply pushoutHom_ext ((e₁.basePullback a).baerSumRep (e₂.basePullback a)) αᵣ
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro y
  obtain ⟨x, rfl⟩ := baerQuotientMk_surjective (e₁.basePullback a) (e₂.basePullback a) y
  apply Subtype.ext
  change (((basePullbackFunctor a).map (baerPushoutHom e₁ e₂ α)).hom.hom
      (((e₁.baerSumRep e₂).basePullbackPushoutHom a α).hom.hom
        ((pushoutMap αᵣ (basePullbackBaerHom e₁ e₂ a)).hom.hom
          ((((e₁.basePullback a).baerSumRep (e₂.basePullback a)).pushoutRelativeHom αᵣ).hom.hom
            (baerQuotientMk (e₁.basePullback a) (e₂.basePullback a) x))))).val =
    ((basePullbackBaerHom (e₁.pushout α) (e₂.pushout α) a).hom.hom
      ((Hom.baerSumMap (e₁.basePullbackPushoutHom a α)
        (e₂.basePullbackPushoutHom a α)).hom.hom
        ((baerPushoutHom (e₁.basePullback a) (e₂.basePullback a) αᵣ).hom.hom
          ((((e₁.basePullback a).baerSumRep (e₂.basePullback a)).pushoutRelativeHom αᵣ).hom.hom
            (baerQuotientMk (e₁.basePullback a) (e₂.basePullback a) x))))).val
  rw [pushoutMap_inl, basePullbackMap_val, basePullbackPushoutHom_inl_val,
    basePullbackBaerHom_mk_val, baerPushoutHom_inl_mk,
    baerPushoutHom_inl_mk, Hom.baerSumMap_apply_mk, basePullbackBaerHom_mk_val]
  apply Prod.ext
  · apply congrArg (baerQuotientMk (e₁.pushout α) (e₂.pushout α))
    apply Subtype.ext
    apply Prod.ext
    · change (e₁.pushoutRelativeHom α).hom.hom x.val.1.val.1 =
        ((e₁.basePullbackPushoutHom a α).hom.hom
          (((e₁.basePullback a).pushoutRelativeHom αᵣ).hom.hom x.val.1)).val.1
      exact (congrArg Prod.fst (basePullbackPushoutHom_inl_val e₁ a α x.val.1)).symm
    · change (e₂.pushoutRelativeHom α).hom.hom x.val.2.val.1 =
        ((e₂.basePullbackPushoutHom a α).hom.hom
          (((e₂.basePullback a).pushoutRelativeHom αᵣ).hom.hom x.val.2)).val.1
      exact (congrArg Prod.fst (basePullbackPushoutHom_inl_val e₂ a α x.val.2)).symm
  · change x.val.1.val.2 =
      ((e₁.basePullbackPushoutHom a α).hom.hom
        (((e₁.basePullback a).pushoutRelativeHom αᵣ).hom.hom x.val.1)).val.2
    exact (congrArg Prod.snd (basePullbackPushoutHom_inl_val e₁ a α x.val.1)).symm

/-- The two actual transport routes have the same algebra map on every source element. -/
theorem baerBaseCoefficientCube_apply
    (x : ↥(((e₁.basePullback a).baerSumRep (e₂.basePullback a)).pushout αᵣ).E) :
    (((basePullbackFunctor a).map (baerPushoutHom e₁ e₂ α)).hom.hom
      (((e₁.baerSumRep e₂).basePullbackPushoutHom a α).hom.hom
        (((pushoutFunctor αᵣ).map (basePullbackBaerHom e₁ e₂ a)).hom.hom x))) =
      (basePullbackBaerHom (e₁.pushout α) (e₂.pushout α) a).hom.hom
        ((Hom.baerSumMap (e₁.basePullbackPushoutHom a α)
          (e₂.basePullbackPushoutHom a α)).hom.hom
          ((baerPushoutHom (e₁.basePullback a) (e₂.basePullback a) αᵣ).hom.hom x)) :=
  congrArg (fun h : (((e₁.basePullback a).baerSumRep (e₂.basePullback a)).pushout αᵣ) ⟶
    ((e₁.pushout α).baerSumRep (e₂.pushout α)).basePullback a => h.hom.hom x)
    (baerBaseCoefficientCube e₁ e₂ a α)

end Cube

end CommAlgCat.FramedSquareZeroExtension
