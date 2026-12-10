/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.BaerPushoutNaturality

/-!
# Identity and composition of actual Baer coefficient comparisons

The actual Baer coefficient-pushout comparison agrees with the canonical
identity comparison. Two successive coefficient comparisons agree with the
comparison for the composite coefficient map, after the actual native
pushout-composition isomorphisms identify the two models.

These are equalities of actual framed algebra maps on all extending elements.
Every comparison is induced by the original quotient inclusions; coefficient
maps and modules remain arbitrary.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory

universe v u

namespace CommAlgCat.FramedSquareZeroExtension

variable {k : Type v} [CommRing k] {S : CommAlgCat.{u} k}
  {M N P : ModuleCat.{u} ↥S}

/-- Two successive pushout generators determine an actual framed map from the iterated pushout. -/
theorem pushoutTwoStepHom_ext {e : FramedSquareZeroExtension S M}
    (α : M.carrier →ₗ[↥S] N.carrier) (β : N.carrier →ₗ[↥S] P.carrier)
    {f : FramedSquareZeroExtension S P} {h i : (e.pushout α).pushout β ⟶ f}
    (hxi : ∀ x : ↥e.E,
      h.hom.hom (((e.pushout α).pushoutRelativeHom β).hom.hom
        ((e.pushoutRelativeHom α).hom.hom x)) =
      i.hom.hom (((e.pushout α).pushoutRelativeHom β).hom.hom
        ((e.pushoutRelativeHom α).hom.hom x))) : h = i := by
  apply pushoutHom_ext (e.pushout α) β
  have hr : ((e.pushout α).pushoutRelativeHom β).comp (RelativeHom.ofHom h) =
      ((e.pushout α).pushoutRelativeHom β).comp (RelativeHom.ofHom i) := by
    apply pushoutRelativeHom_ext e α β
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro x
    exact hxi x
  exact congrArg RelativeHom.hom hr

/-- The actual pushout-composition map flattens the two original quotient inclusions. -/
@[simp]
theorem pushoutCompositionHom_inl (e : FramedSquareZeroExtension S M)
    (α : M.carrier →ₗ[↥S] N.carrier) (β : N.carrier →ₗ[↥S] P.carrier) (x : ↥e.E) :
    (pushoutCompositionHom e α β).hom.hom
      (((e.pushout α).pushoutRelativeHom β).hom.hom ((e.pushoutRelativeHom α).hom.hom x)) =
        (e.pushoutRelativeHom (β.comp α)).hom.hom x := by
  calc
    _ = (pushoutCompositionMiddle e α β).hom.hom ((e.pushoutRelativeHom α).hom.hom x) :=
      congrArg (fun f : (e.pushout α).E ⟶ (e.pushout (β.comp α)).E =>
        f.hom ((e.pushoutRelativeHom α).hom.hom x)) (pushoutCompositionHom_comp_hom e α β)
    _ = _ := congrArg (fun f : e.E ⟶ (e.pushout (β.comp α)).E => f.hom x)
      (pushoutCompositionMiddle_comp_hom e α β)

/-- The actual identity coefficient comparison reads each original extending element. -/
@[simp]
theorem pushoutIdentityHom_inl (e : FramedSquareZeroExtension S M) (x : ↥e.E) :
    (pushoutIdentityHom e).hom.hom
      ((e.pushoutRelativeHom (LinearMap.id : M.carrier →ₗ[↥S] M.carrier)).hom.hom x) = x :=
  congrArg (fun f : e.E ⟶ e.E => f.hom x) (pushoutIdentityHom_comp_hom e)

/-- The actual Baer comparison for the identity coefficient map agrees with identity pushout. -/
theorem baerPushoutIdentity_coherence (e₁ e₂ : FramedSquareZeroExtension S M) :
    baerPushoutHom e₁ e₂ (LinearMap.id : M.carrier →ₗ[↥S] M.carrier) ≫
        Hom.baerSumMap (pushoutIdentityHom e₁) (pushoutIdentityHom e₂) =
      pushoutIdentityHom (e₁.baerSumRep e₂) := by
  apply pushoutHom_ext (e₁.baerSumRep e₂) LinearMap.id
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro y
  obtain ⟨x, rfl⟩ := baerQuotientMk_surjective e₁ e₂ y
  change (Hom.baerSumMap (pushoutIdentityHom e₁) (pushoutIdentityHom e₂)).hom.hom
      ((baerPushoutHom e₁ e₂ LinearMap.id).hom.hom
        (((e₁.baerSumRep e₂).pushoutRelativeHom LinearMap.id).hom.hom
          (baerQuotientMk e₁ e₂ x))) =
    (pushoutIdentityHom (e₁.baerSumRep e₂)).hom.hom
      (((e₁.baerSumRep e₂).pushoutRelativeHom LinearMap.id).hom.hom (baerQuotientMk e₁ e₂ x))
  rw [baerPushoutHom_inl_mk, Hom.baerSumMap_apply_mk, pushoutIdentityHom_inl]
  apply congrArg (baerQuotientMk e₁ e₂)
  apply Subtype.ext
  apply Prod.ext
  · exact pushoutIdentityHom_inl e₁ x.val.1
  · exact pushoutIdentityHom_inl e₂ x.val.2

/-- Successive actual coefficient comparisons agree after the actual pushout-composition maps. -/
theorem baerPushoutComposition_coherence (e₁ e₂ : FramedSquareZeroExtension S M)
    (α : M.carrier →ₗ[↥S] N.carrier) (β : N.carrier →ₗ[↥S] P.carrier) :
    (pushoutCompositionIso (e₁.baerSumRep e₂) α β).hom ≫
        baerPushoutHom e₁ e₂ (β.comp α) =
      (pushoutFunctor β).map (baerPushoutHom e₁ e₂ α) ≫
        baerPushoutHom (e₁.pushout α) (e₂.pushout α) β ≫
        Hom.baerSumMap (pushoutCompositionIso e₁ α β).hom
          (pushoutCompositionIso e₂ α β).hom := by
  apply pushoutTwoStepHom_ext α β
  intro y
  obtain ⟨x, rfl⟩ := baerQuotientMk_surjective e₁ e₂ y
  change (baerPushoutHom e₁ e₂ (β.comp α)).hom.hom
      ((pushoutCompositionHom (e₁.baerSumRep e₂) α β).hom.hom
        ((((e₁.baerSumRep e₂).pushout α).pushoutRelativeHom β).hom.hom
          (((e₁.baerSumRep e₂).pushoutRelativeHom α).hom.hom (baerQuotientMk e₁ e₂ x)))) =
    (Hom.baerSumMap (pushoutCompositionIso e₁ α β).hom
      (pushoutCompositionIso e₂ α β).hom).hom.hom
      ((baerPushoutHom (e₁.pushout α) (e₂.pushout α) β).hom.hom
        ((pushoutMap β (baerPushoutHom e₁ e₂ α)).hom.hom
          ((((e₁.baerSumRep e₂).pushout α).pushoutRelativeHom β).hom.hom
            (((e₁.baerSumRep e₂).pushoutRelativeHom α).hom.hom (baerQuotientMk e₁ e₂ x)))))
  rw [pushoutCompositionHom_inl, baerPushoutHom_inl_mk, pushoutMap_inl,
    baerPushoutHom_inl_mk, baerPushoutHom_inl_mk, Hom.baerSumMap_apply_mk]
  apply congrArg (baerQuotientMk (e₁.pushout (β.comp α)) (e₂.pushout (β.comp α)))
  apply Subtype.ext
  apply Prod.ext
  · exact (pushoutCompositionHom_inl e₁ α β x.val.1).symm
  · exact (pushoutCompositionHom_inl e₂ α β x.val.2).symm

end CommAlgCat.FramedSquareZeroExtension
