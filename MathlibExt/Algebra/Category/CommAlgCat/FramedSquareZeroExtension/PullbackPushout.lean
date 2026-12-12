/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.Pullback
public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.PushoutUniversal

/-!
# Commutation of base pullback with coefficient pushout

The compatible-pair map sends `(x, s′)` to `(pushoutInl x, s′)`. Descent
through the coefficient pushout then sends `[((x, s′), n)]` to `([x, n], s′)`.
The projection and fixed kernel framing are retained, so the resulting framed
map is an isomorphism. The base map and coefficient map are arbitrary, and the
coefficient modules may be nonflat.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory

universe v u

namespace CommAlgCat.FramedSquareZeroExtension

variable {k : Type v} [CommRing k] {S S' : CommAlgCat.{u} k}
variable {M N : ModuleCat.{u} ↥S}

/-- The original coefficient inclusion defines the actual compatible-pair map. -/
def basePullbackPushoutInl (e : FramedSquareZeroExtension S M) (f : S' ⟶ S)
    (φ : M.carrier →ₗ[↥S] N.carrier) :
    e.basePullbackRing f ⟶ (e.pushout φ).basePullbackRing f :=
  (e.pushout φ).basePullbackLift f (e.basePullbackFst f ≫ e.pushoutInl φ)
    (e.basePullbackProj f) (by
      change (e.basePullbackFst f ≫ e.pushoutInl φ) ≫ e.pushoutQuotientProj φ =
        e.basePullbackProj f ≫ f
      rw [Category.assoc, e.pushoutInl_proj φ]
      exact e.basePullback_comm f)

/-- The compatible-pair map retains the new base coordinate literally. -/
@[simp]
theorem basePullbackPushoutInl_val (e : FramedSquareZeroExtension S M) (f : S' ⟶ S)
    (φ : M.carrier →ₗ[↥S] N.carrier) (x : ↥(e.basePullbackRing f)) :
    ((e.basePullbackPushoutInl f φ).hom x).val =
      ((e.pushoutInl φ).hom x.val.1, x.val.2) := rfl

/-- The compatible-pair map commutes with the new base projection. -/
@[simp]
theorem basePullbackPushoutInl_proj (e : FramedSquareZeroExtension S M) (f : S' ⟶ S)
    (φ : M.carrier →ₗ[↥S] N.carrier) :
    e.basePullbackPushoutInl f φ ≫ (e.pushout φ).basePullbackProj f =
      e.basePullbackProj f :=
  (e.pushout φ).basePullbackLift_proj f _ _ _

/-- The actual compatible-pair map realizes the native restricted coefficient map. -/
theorem basePullbackPushoutInl_frame (e : FramedSquareZeroExtension S M) (f : S' ⟶ S)
    (φ : M.carrier →ₗ[↥S] N.carrier)
    (x : ↥(projectionKernel (e.basePullbackProj f)))
    (hx : (e.basePullbackPushoutInl f φ).hom x.val ∈
      projectionKernel ((e.pushout φ).basePullbackProj f)) :
    (e.pushout φ).basePullbackKernelAddEquiv f
        ⟨(e.basePullbackPushoutInl f φ).hom x.val, hx⟩ =
      ((ModuleCat.restrictScalars f.hom.toRingHom).map
        (ModuleCat.ofHom (X := M) (Y := N) φ)).hom
        (e.basePullbackKernelAddEquiv f x) := by
  have hcoord : (e.pushout φ).basePullbackKernelFst f
      ⟨(e.basePullbackPushoutInl f φ).hom x.val, hx⟩ =
        (e.pushoutRelativeHom φ).kernelMap (e.basePullbackKernelFst f x) := by
    apply Subtype.ext
    rfl
  change (e.pushout φ).kerIso ((e.pushout φ).basePullbackKernelFst f
      ⟨(e.basePullbackPushoutInl f φ).hom x.val, hx⟩) =
    φ (e.kerIso (e.basePullbackKernelFst f x))
  rw [hcoord]
  exact (e.pushoutRelativeHom φ).kernelMap_frame (e.basePullbackKernelFst f x)

section Comparison

variable (e : FramedSquareZeroExtension S M) (f : S' ⟶ S)
variable (φ : M.carrier →ₗ[↥S] N.carrier)

/-- Pulling back the actual coefficient inclusion gives the restricted relative map. -/
def basePullbackPushoutRelativeHom :
    RelativeHom (((ModuleCat.restrictScalars f.hom.toRingHom).map
      (ModuleCat.ofHom (X := M) (Y := N) φ)).hom)
      (e.basePullback f) ((e.pushout φ).basePullback f) where
  hom := e.basePullbackPushoutInl f φ
  comm := e.basePullbackPushoutInl_proj f φ
  frame x hx := e.basePullbackPushoutInl_frame f φ x hx

/-- The universal quotient descent is a fixed-coefficient framed extension map. -/
def basePullbackPushoutHom :
    Hom ((e.basePullback f).pushout (((ModuleCat.restrictScalars f.hom.toRingHom).map
      (ModuleCat.ofHom (X := M) (Y := N) φ)).hom))
      ((e.pushout φ).basePullback f) :=
  (e.basePullback f).pushoutDesc (((ModuleCat.restrictScalars f.hom.toRingHom).map
      (ModuleCat.ofHom (X := M) (Y := N) φ)).hom)
    (e.basePullbackPushoutRelativeHom f φ)

/-- Descent preserves the actual projection to S′. -/
theorem basePullbackPushoutHom_proj :
    (e.basePullbackPushoutHom f φ).hom ≫ ((e.pushout φ).basePullback f).proj =
      ((e.basePullback f).pushout (((ModuleCat.restrictScalars f.hom.toRingHom).map
      (ModuleCat.ofHom (X := M) (Y := N) φ)).hom)).proj :=
  (e.basePullbackPushoutHom f φ).comm

/-- Descent induces the identity in the fixed restricted coefficient framing. -/
theorem basePullbackPushoutHom_frame
    (x : ↥((e.basePullback f).pushout (((ModuleCat.restrictScalars f.hom.toRingHom).map
      (ModuleCat.ofHom (X := M) (Y := N) φ)).hom)).ker)
    (hx : (e.basePullbackPushoutHom f φ).hom x.val ∈
      ((e.pushout φ).basePullback f).ker) :
    ((e.pushout φ).basePullback f).kerIso
        ⟨(e.basePullbackPushoutHom f φ).hom x.val, hx⟩ =
      ((e.basePullback f).pushout (((ModuleCat.restrictScalars f.hom.toRingHom).map
      (ModuleCat.ofHom (X := M) (Y := N) φ)).hom)).kerIso x :=
  (e.basePullbackPushoutHom f φ).frame x hx

/-- The actual descended quotient map sends [((x,s′),n)] to ([x,n],s′). -/
@[simp]
theorem basePullbackPushoutHom_mk_val
    (z : ↥((e.basePullback f).pushoutAmbient
      ((ModuleCat.restrictScalars f.hom.toRingHom).obj N))) :
    ((e.basePullbackPushoutHom f φ).hom
        (((e.basePullback f).pushoutQuotientMk (((ModuleCat.restrictScalars f.hom.toRingHom).map
      (ModuleCat.ofHom (X := M) (Y := N) φ)).hom)).hom z)).val =
      ((e.pushoutQuotientMk φ).hom (z.fst.val.1, z.snd), z.fst.val.2) := by
  rw [basePullbackPushoutHom, pushoutDesc_mk]
  change TrivSqZeroExt ↥(e.basePullback f).E
    ((ModuleCat.restrictScalars f.hom.toRingHom).obj N).carrier at z
  let a : ↥(e.basePullbackRing f) := z.fst
  let n' : ((ModuleCat.restrictScalars f.hom.toRingHom).obj N).carrier := z.snd
  let n : N.carrier := n'
  change ((e.basePullbackPushoutInl f φ).hom a).val +
      (((e.pushout φ).basePullback f).framingInclusion n').val =
    ((e.pushoutQuotientMk φ).hom (a.val.1, n), a.val.2)
  have hframe : (((e.pushout φ).basePullback f).framingInclusion n').val =
      (e.pushoutInr φ n, 0) := by
    change (((e.pushout φ).basePullback f).kerIso.symm n').val.val = _
    rw [basePullback_kerIso_symm_val]
    change (((e.pushout φ).kerIso.symm n).val, (0 : S')) = (e.pushoutInr φ n, 0)
    rw [pushout_kerIso_symm_val]
    rfl
  rw [basePullbackPushoutInl_val, hframe]
  apply Prod.ext
  · change (e.pushoutInl φ).hom a.val.1 + e.pushoutInr φ n =
      (e.pushoutQuotientMk φ).hom (a.val.1, n)
    exact (e.pushoutQuotientMk_eq_inl_add_inr φ (a.val.1, n)).symm
  · exact add_zero a.val.2

/-- Base pullback commutes with arbitrary coefficient pushout as a framed isomorphism.
The inverse is the explicit quotient map; invertibility is earned by `Hom.iso`. -/
def basePullbackPushoutIso :
    (e.pushout φ).basePullback f ≅
      (e.basePullback f).pushout (((ModuleCat.restrictScalars f.hom.toRingHom).map
      (ModuleCat.ofHom (X := M) (Y := N) φ)).hom) where
  hom := (e.basePullbackPushoutHom f φ).inv
  inv := e.basePullbackPushoutHom f φ
  hom_inv_id := Hom.inv_comp (e.basePullbackPushoutHom f φ)
  inv_hom_id := Hom.comp_inv (e.basePullbackPushoutHom f φ)

/-- The inverse isomorphism is the actual compatible-pair quotient descent. -/
@[simp]
theorem basePullbackPushoutIso_inv :
    (e.basePullbackPushoutIso f φ).inv = e.basePullbackPushoutHom f φ := rfl

/-- The forward framed isomorphism also preserves the actual projection to S′. -/
theorem basePullbackPushoutIso_hom_proj :
    (e.basePullbackPushoutIso f φ).hom.hom ≫
      ((e.basePullback f).pushout (((ModuleCat.restrictScalars f.hom.toRingHom).map
      (ModuleCat.ofHom (X := M) (Y := N) φ)).hom)).proj =
      ((e.pushout φ).basePullback f).proj :=
  (e.basePullbackPushoutIso f φ).hom.comm

/-- The forward isomorphism induces the identity on the restricted coefficient module. -/
theorem basePullbackPushoutIso_hom_frame
    (x : ↥((e.pushout φ).basePullback f).ker)
    (hx : (e.basePullbackPushoutIso f φ).hom.hom x.val ∈
      ((e.basePullback f).pushout (((ModuleCat.restrictScalars f.hom.toRingHom).map
      (ModuleCat.ofHom (X := M) (Y := N) φ)).hom)).ker) :
    ((e.basePullback f).pushout (((ModuleCat.restrictScalars f.hom.toRingHom).map
      (ModuleCat.ofHom (X := M) (Y := N) φ)).hom)).kerIso
        ⟨(e.basePullbackPushoutIso f φ).hom.hom x.val, hx⟩ =
      ((e.pushout φ).basePullback f).kerIso x :=
  (e.basePullbackPushoutIso f φ).hom.frame x hx

end Comparison

end CommAlgCat.FramedSquareZeroExtension
