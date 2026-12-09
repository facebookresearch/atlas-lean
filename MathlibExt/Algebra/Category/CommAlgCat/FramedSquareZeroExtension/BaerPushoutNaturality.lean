/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.BaerAffine
public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.Automorphisms.RelativeHomTorsorNaturality

/-!
# Coefficient-pushout naturality of actual Baer maps

The existing relative Baer map of the two canonical coefficient inclusions
has an actual universal framed factor. This is the canonical isomorphism
from the pushout of the Baer representative to the Baer representative of
the two pushouts.

The comparison is natural in both actual framed maps. A commutative square
of arbitrary coefficient maps gives the full relative naturality square.
Its derivation coordinates retain the actual target coefficient transport.
No coefficient map is required to be flat or invertible.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory
open scoped ModuleCat.Algebra

universe v u

namespace CommAlgCat.FramedSquareZeroExtension

variable {k : Type v} [CommRing k] {S : CommAlgCat.{u} k}
  {M N M' N' : ModuleCat.{u} ↥S}

/-- The actual coefficient-pushout comparison is the universal factor of the two inclusions. -/
def baerPushoutHom (e₁ e₂ : FramedSquareZeroExtension S M)
    (α : M.carrier →ₗ[↥S] N.carrier) :
    (e₁.baerSumRep e₂).pushout α ⟶ (e₁.pushout α).baerSumRep (e₂.pushout α) :=
  (e₁.baerSumRep e₂).pushoutDesc α
    ((e₁.pushoutRelativeHom α).baerSumRep (e₂.pushoutRelativeHom α))

/-- The comparison retains the actual original Baer algebra-map square. -/
theorem baerPushoutHom_comp_hom (e₁ e₂ : FramedSquareZeroExtension S M)
    (α : M.carrier →ₗ[↥S] N.carrier) :
    ((e₁.baerSumRep e₂).pushoutRelativeHom α).hom ≫ (baerPushoutHom e₁ e₂ α).hom =
      ((e₁.pushoutRelativeHom α).baerSumRep (e₂.pushoutRelativeHom α)).hom :=
  (e₁.baerSumRep e₂).pushoutDesc_comp_hom α
    ((e₁.pushoutRelativeHom α).baerSumRep (e₂.pushoutRelativeHom α))

/-- The comparison maps the actual canonical fiber lift by both original coefficient inclusions. -/
@[simp]
theorem baerPushoutHom_inl_mk (e₁ e₂ : FramedSquareZeroExtension S M)
    (α : M.carrier →ₗ[↥S] N.carrier) (x : e₁.baerFiber e₂) :
    (baerPushoutHom e₁ e₂ α).hom.hom
      (((e₁.baerSumRep e₂).pushoutRelativeHom α).hom.hom (baerQuotientMk e₁ e₂ x)) =
        baerQuotientMk (e₁.pushout α) (e₂.pushout α)
          (RelativeHom.baerFiberMap (e₁.pushoutRelativeHom α) (e₂.pushoutRelativeHom α) x) := by
  calc
    _ = ((e₁.pushoutRelativeHom α).baerSumRep (e₂.pushoutRelativeHom α)).hom.hom
        (baerQuotientMk e₁ e₂ x) :=
      congrArg (fun h : (e₁.baerSumRep e₂).E ⟶
        ((e₁.pushout α).baerSumRep (e₂.pushout α)).E => h.hom (baerQuotientMk e₁ e₂ x))
        (baerPushoutHom_comp_hom e₁ e₂ α)
    _ = _ := RelativeHom.baerSumRep_apply_mk _ _ x

/-- The fixed target framing is retained by the actual pushout comparison. -/
@[simp]
theorem baerPushoutHom_framingInclusion (e₁ e₂ : FramedSquareZeroExtension S M)
    (α : M.carrier →ₗ[↥S] N.carrier) (n : N.carrier) :
    (baerPushoutHom e₁ e₂ α).hom.hom (((e₁.baerSumRep e₂).pushout α).framingInclusion n) =
      ((e₁.pushout α).baerSumRep (e₂.pushout α)).framingInclusion n :=
  Hom.map_framingInclusion (baerPushoutHom e₁ e₂ α) n

/-- The canonical pushout comparison is an actual framed isomorphism. -/
def baerPushoutIso (e₁ e₂ : FramedSquareZeroExtension S M)
    (α : M.carrier →ₗ[↥S] N.carrier) :
    (e₁.baerSumRep e₂).pushout α ≅ (e₁.pushout α).baerSumRep (e₂.pushout α) :=
  asIso (baerPushoutHom e₁ e₂ α)

/-- The canonical isomorphism has the actual universal framed map as hom. -/
@[simp]
theorem baerPushoutIso_hom (e₁ e₂ : FramedSquareZeroExtension S M)
    (α : M.carrier →ₗ[↥S] N.carrier) :
    (baerPushoutIso e₁ e₂ α).hom = baerPushoutHom e₁ e₂ α := rfl

/-- The pushout of an actual framed map retains its canonical original algebra image. -/
@[simp]
theorem pushoutMap_inl (α : M.carrier →ₗ[↥S] N.carrier)
    {e f : FramedSquareZeroExtension S M} (h : e ⟶ f) (x : ↥e.E) :
    (pushoutMap α h).hom.hom ((e.pushoutRelativeHom α).hom.hom x) =
      (f.pushoutRelativeHom α).hom.hom (h.hom.hom x) :=
  congrArg (fun a : e.E ⟶ (f.pushout α).E => a.hom x) (pushoutMap_comp_hom α h)

namespace Hom

variable {e₁ e₂ f₁ f₂ : FramedSquareZeroExtension S M}

/-- The canonical coefficient-pushout Baer comparison is natural in both actual framed maps. -/
theorem baerPushout_naturality (α : M.carrier →ₗ[↥S] N.carrier)
    (h₁ : e₁ ⟶ f₁) (h₂ : e₂ ⟶ f₂) :
    (pushoutFunctor α).map (baerSumMap h₁ h₂) ≫ baerPushoutHom f₁ f₂ α =
      baerPushoutHom e₁ e₂ α ≫
        baerSumMap ((pushoutFunctor α).map h₁) ((pushoutFunctor α).map h₂) := by
  apply pushoutHom_ext (e₁.baerSumRep e₂) α
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro y
  obtain ⟨x, rfl⟩ := baerQuotientMk_surjective e₁ e₂ y
  change (baerPushoutHom f₁ f₂ α).hom.hom
      ((pushoutMap α (baerSumMap h₁ h₂)).hom.hom
        (((e₁.baerSumRep e₂).pushoutRelativeHom α).hom.hom (baerQuotientMk e₁ e₂ x))) =
    (baerSumMap (pushoutMap α h₁) (pushoutMap α h₂)).hom.hom
      ((baerPushoutHom e₁ e₂ α).hom.hom
        (((e₁.baerSumRep e₂).pushoutRelativeHom α).hom.hom (baerQuotientMk e₁ e₂ x)))
  rw [pushoutMap_inl, baerSumMap_apply_mk,
    baerPushoutHom_inl_mk, baerPushoutHom_inl_mk, baerSumMap_apply_mk]
  apply congrArg (baerQuotientMk (f₁.pushout α) (f₂.pushout α))
  apply Subtype.ext
  apply Prod.ext
  · exact (pushoutMap_inl α h₁ x.val.1).symm
  · exact (pushoutMap_inl α h₂ x.val.2).symm

/-- Derivation automorphisms commute with the actual canonical coefficient comparison. -/
theorem baerPushout_derivation_naturality (e₁ e₂ : FramedSquareZeroExtension S M)
    (α : M.carrier →ₗ[↥S] N.carrier) (d₁ d₂ : Derivation k ↥S M.carrier) :
    ofDerivation ((e₁.baerSumRep e₂).pushout α) (α.compDer (d₁ + d₂)) ≫
      baerPushoutHom e₁ e₂ α =
    baerPushoutHom e₁ e₂ α ≫
      baerSumMap (ofDerivation (e₁.pushout α) (α.compDer d₁))
        (ofDerivation (e₂.pushout α) (α.compDer d₂)) := by
  rw [baerSumMap_ofDerivation, ← (α.compDer).map_add]
  exact derivation_naturality (baerPushoutHom e₁ e₂ α) _

end Hom

/-- The canonical coefficient comparison is a native natural isomorphism of Baer bifunctors. -/
def baerPushoutFunctorIso (α : M.carrier →ₗ[↥S] N.carrier) :
    baerSumFunctor (S := S) (M := M) ⋙ pushoutFunctor α ≅
      (pushoutFunctor α).prod (pushoutFunctor α) ⋙ baerSumFunctor (S := S) (M := N) :=
  NatIso.ofComponents (fun e => baerPushoutIso e.1 e.2 α)
    (by
      intro e f h
      exact Hom.baerPushout_naturality α h.1 h.2)

namespace RelativeHom

variable {φ : M.carrier →ₗ[↥S] N.carrier}
  {e₁ e₂ : FramedSquareZeroExtension S M} {f₁ f₂ : FramedSquareZeroExtension S N}

/-- A commuting coefficient square is compatible with both actual Baer variables. -/
theorem baerPushout_square_naturality (h₁ : RelativeHom φ e₁ f₁) (h₂ : RelativeHom φ e₂ f₂)
    (α : M.carrier →ₗ[↥S] M'.carrier) (β : N.carrier →ₗ[↥S] N'.carrier)
    (φ' : M'.carrier →ₗ[↥S] N'.carrier) (hSquare : β.comp φ = φ'.comp α) :
    (ofHom (baerPushoutHom e₁ e₂ α)).comp
        ((h₁.pushoutAlong α β φ' hSquare).baerSumRep (h₂.pushoutAlong α β φ' hSquare)) =
      ((h₁.baerSumRep h₂).pushoutAlong α β φ' hSquare).comp
        (ofHom (baerPushoutHom f₁ f₂ β)) := by
  apply pushoutRelativeHom_ext (e₁.baerSumRep e₂) α φ'
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro y
  obtain ⟨x, rfl⟩ := baerQuotientMk_surjective e₁ e₂ y
  change ((h₁.pushoutAlong α β φ' hSquare).baerSumRep
      (h₂.pushoutAlong α β φ' hSquare)).hom.hom
      ((baerPushoutHom e₁ e₂ α).hom.hom
        (((e₁.baerSumRep e₂).pushoutRelativeHom α).hom.hom (baerQuotientMk e₁ e₂ x))) =
    (baerPushoutHom f₁ f₂ β).hom.hom
      (((h₁.baerSumRep h₂).pushoutAlong α β φ' hSquare).hom.hom
        (((e₁.baerSumRep e₂).pushoutRelativeHom α).hom.hom (baerQuotientMk e₁ e₂ x)))
  rw [baerPushoutHom_inl_mk, baerSumRep_apply_mk,
    pushoutAlong_inl, baerSumRep_apply_mk, baerPushoutHom_inl_mk]
  apply congrArg (baerQuotientMk (f₁.pushout β) (f₂.pushout β))
  apply Subtype.ext
  apply Prod.ext
  · exact pushoutAlong_inl h₁ α β φ' hSquare x.val.1
  · exact pushoutAlong_inl h₂ α β φ' hSquare x.val.2

/-- The actual two-variable square transports native derivation differences by its target map. -/
theorem baerPushout_square_derivation_vsub
    (h₁ i₁ : RelativeHom φ e₁ f₁) (h₂ i₂ : RelativeHom φ e₂ f₂)
    (α : M.carrier →ₗ[↥S] M'.carrier) (β : N.carrier →ₗ[↥S] N'.carrier)
    (φ' : M'.carrier →ₗ[↥S] N'.carrier) (hSquare : β.comp φ = φ'.comp α) :
    ((h₁.pushoutAlong α β φ' hSquare).baerSumRep (h₂.pushoutAlong α β φ' hSquare) -ᵥ
      (i₁.pushoutAlong α β φ' hSquare).baerSumRep (i₂.pushoutAlong α β φ' hSquare) :
        Derivation k ↥S N'.carrier) =
      β.compDer ((h₁ -ᵥ i₁ : Derivation k ↥S N.carrier) + (h₂ -ᵥ i₂)) := by
  rw [baerSumRep_derivation_vsub, derivation_vsub_pushoutAlong,
    derivation_vsub_pushoutAlong, (β.compDer).map_add]

/-- Its actual relative reference coordinates retain the same native target coefficient transport. -/
theorem derivationEquivOf_baerPushout_square
    (i₁ h₁ : RelativeHom φ e₁ f₁) (i₂ h₂ : RelativeHom φ e₂ f₂)
    (α : M.carrier →ₗ[↥S] M'.carrier) (β : N.carrier →ₗ[↥S] N'.carrier)
    (φ' : M'.carrier →ₗ[↥S] N'.carrier) (hSquare : β.comp φ = φ'.comp α) :
    derivationEquivOf
        ((i₁.pushoutAlong α β φ' hSquare).baerSumRep (i₂.pushoutAlong α β φ' hSquare))
        ((h₁.pushoutAlong α β φ' hSquare).baerSumRep (h₂.pushoutAlong α β φ' hSquare)) =
      β.compDer (derivationEquivOf i₁ h₁ + derivationEquivOf i₂ h₂) :=
  baerPushout_square_derivation_vsub h₁ i₁ h₂ i₂ α β φ' hSquare

end RelativeHom

end CommAlgCat.FramedSquareZeroExtension
