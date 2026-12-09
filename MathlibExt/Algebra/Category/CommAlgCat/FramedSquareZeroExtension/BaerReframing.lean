/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.BaerDerivations

/-!
# Actual coefficient-reframing comparisons for Baer maps

The relative Baer map of the two existing coefficient-reframing maps becomes
an actual framed map after the source Baer representative is reframed. Its
literal quotient formula yields the canonical isomorphism and its naturality
in both original algebra maps.

Native derivations transport by the actual coefficient linear equivalence.
The framing-inclusion formula proves that the existing reframing functor
retains the corresponding algebra map. No extension-class comparison is
assumed.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory
open scoped ModuleCat.Algebra

universe v u

namespace CommAlgCat.FramedSquareZeroExtension

variable {k : Type v} [CommRing k] {S : CommAlgCat.{u} k}
  {M N : ModuleCat.{u} ↥S}

/-- The existing reframing retains the actual kernel inclusion after the coefficient equivalence. -/
theorem reframe_framingInclusion (e : FramedSquareZeroExtension S M)
    (α : M.carrier ≃ₗ[↥S] N.carrier) (m : M.carrier) :
    (e.reframe α).framingInclusion (α m) = e.framingInclusion m := by
  have h : (e.reframe α).kerIso.symm (α m) = e.kerIso.symm m := by
    apply (e.reframe α).kerIso.injective
    rw [LinearEquiv.apply_symm_apply, reframe_kerIso, LinearEquiv.apply_symm_apply]
  exact congrArg Subtype.val h

/-- The actual two-variable coefficient-reframing comparison is the old relative Baer quotient map. -/
def baerReframeHom (e₁ e₂ : FramedSquareZeroExtension S M)
    (α : M.carrier ≃ₗ[↥S] N.carrier) :
    (e₁.baerSumRep e₂).reframe α ⟶ (e₁.reframe α).baerSumRep (e₂.reframe α) where
  hom := ((relativeReframe e₁ α).baerSumRep (relativeReframe e₂ α)).hom
  comm := ((relativeReframe e₁ α).baerSumRep (relativeReframe e₂ α)).comm
  frame x hx := ((relativeReframe e₁ α).baerSumRep (relativeReframe e₂ α)).frame x hx

/-- The actual reframing comparison retains the original coordinate-wise quotient formula. -/
@[simp]
theorem baerReframeHom_mk (e₁ e₂ : FramedSquareZeroExtension S M)
    (α : M.carrier ≃ₗ[↥S] N.carrier) (x : e₁.baerFiber e₂) :
    (baerReframeHom e₁ e₂ α).hom.hom (baerQuotientMk e₁ e₂ x) =
      baerQuotientMk (e₁.reframe α) (e₂.reframe α)
        (RelativeHom.baerFiberMap (relativeReframe e₁ α) (relativeReframe e₂ α) x) :=
  RelativeHom.baerSumRep_apply_mk (relativeReframe e₁ α) (relativeReframe e₂ α) x

/-- The existing two actual reframing maps leave both original algebra coordinates unchanged. -/
@[simp]
theorem baerReframeFiber_val (e₁ e₂ : FramedSquareZeroExtension S M)
    (α : M.carrier ≃ₗ[↥S] N.carrier) (x : e₁.baerFiber e₂) :
    (RelativeHom.baerFiberMap (relativeReframe e₁ α) (relativeReframe e₂ α) x).val = x.val :=
  rfl

/-- The actual reframing comparison earns its native framed isomorphism. -/
def baerReframeIso (e₁ e₂ : FramedSquareZeroExtension S M)
    (α : M.carrier ≃ₗ[↥S] N.carrier) :
    (e₁.baerSumRep e₂).reframe α ≅ (e₁.reframe α).baerSumRep (e₂.reframe α) :=
  asIso (baerReframeHom e₁ e₂ α)

/-- The canonical isomorphism retains the actual relative Baer quotient hom. -/
@[simp]
theorem baerReframeIso_hom (e₁ e₂ : FramedSquareZeroExtension S M)
    (α : M.carrier ≃ₗ[↥S] N.carrier) :
    (baerReframeIso e₁ e₂ α).hom = baerReframeHom e₁ e₂ α := rfl

namespace Hom

variable {e₁ e₂ f₁ f₂ : FramedSquareZeroExtension S M}

/-- The actual Baer coefficient-reframing comparison is natural in both original algebra maps. -/
theorem baerReframe_naturality (α : M.carrier ≃ₗ[↥S] N.carrier)
    (h₁ : e₁ ⟶ f₁) (h₂ : e₂ ⟶ f₂) :
    (pushoutReframeFunctor α).map (baerSumMap h₁ h₂) ≫ baerReframeHom f₁ f₂ α =
      baerReframeHom e₁ e₂ α ≫
        baerSumMap ((pushoutReframeFunctor α).map h₁) ((pushoutReframeFunctor α).map h₂) := by
  apply Hom.ext
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro y
  obtain ⟨x, rfl⟩ := baerQuotientMk_surjective e₁ e₂ y
  change (baerReframeHom f₁ f₂ α).hom.hom
      ((baerSumMap h₁ h₂).hom.hom (baerQuotientMk e₁ e₂ x)) =
    (baerSumMap (pushoutReframeMap α h₁) (pushoutReframeMap α h₂)).hom.hom
      ((baerReframeHom e₁ e₂ α).hom.hom (baerQuotientMk e₁ e₂ x))
  have hx : RelativeHom.baerFiberMap (relativeReframe f₁ α) (relativeReframe f₂ α)
        (RelativeHom.baerFiberMap (RelativeHom.ofHom h₁) (RelativeHom.ofHom h₂) x) =
      RelativeHom.baerFiberMap (RelativeHom.ofHom (pushoutReframeMap α h₁))
        (RelativeHom.ofHom (pushoutReframeMap α h₂))
        (RelativeHom.baerFiberMap (relativeReframe e₁ α) (relativeReframe e₂ α) x) :=
    Subtype.ext rfl
  simpa only [baerSumMap_apply_mk, baerReframeHom_mk] using
    congrArg (baerQuotientMk (f₁.reframe α) (f₂.reframe α)) hx

/-- The existing reframing functor transports a native derivation by the actual coefficient equivalence. -/
@[simp]
theorem reframe_ofDerivation (e : FramedSquareZeroExtension S M)
    (α : M.carrier ≃ₗ[↥S] N.carrier) (d : Derivation k ↥S M.carrier) :
    (pushoutReframeFunctor α).map (ofDerivation e d) =
      ofDerivation (e.reframe α) (α.toLinearMap.compDer d) := by
  apply Hom.ext
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro x
  change (ofDerivation e d).hom.hom x =
    (ofDerivation (e.reframe α) (α.toLinearMap.compDer d)).hom.hom x
  rw [ofDerivation_apply, ofDerivation_apply]
  change x + e.framingInclusion (d (e.proj.hom x)) =
    x + (e.reframe α).framingInclusion (α (d (e.proj.hom x)))
  rw [reframe_framingInclusion]

/-- Native derivation transport agrees with the actual algebra map of coefficient reframing. -/
@[simp]
theorem toDerivation_reframe (e : FramedSquareZeroExtension S M)
    (α : M.carrier ≃ₗ[↥S] N.carrier) (h : e ⟶ e) :
    ((pushoutReframeFunctor α).map h).toDerivation = α.toLinearMap.compDer h.toDerivation := by
  have hh := reframe_ofDerivation e α h.toDerivation
  rw [ofDerivation_toDerivation] at hh
  rw [hh, toDerivation_ofDerivation]

/-- The actual Baer reframing comparison retains the sum of both transported derivations. -/
theorem baerReframe_derivation_naturality (e₁ e₂ : FramedSquareZeroExtension S M)
    (α : M.carrier ≃ₗ[↥S] N.carrier) (d₁ d₂ : Derivation k ↥S M.carrier) :
    ofDerivation ((e₁.baerSumRep e₂).reframe α) (α.toLinearMap.compDer (d₁ + d₂)) ≫
        baerReframeHom e₁ e₂ α =
      baerReframeHom e₁ e₂ α ≫
        baerSumMap (ofDerivation (e₁.reframe α) (α.toLinearMap.compDer d₁))
          (ofDerivation (e₂.reframe α) (α.toLinearMap.compDer d₂)) := by
  rw [baerSumMap_ofDerivation, ← (α.toLinearMap.compDer).map_add]
  exact derivation_naturality (baerReframeHom e₁ e₂ α) _

end Hom

/-- The actual two-variable reframing comparisons form a native natural isomorphism. -/
def baerReframeFunctorIso (α : M.carrier ≃ₗ[↥S] N.carrier) :
    baerSumFunctor (S := S) (M := M) ⋙ pushoutReframeFunctor α ≅
      (pushoutReframeFunctor α).prod (pushoutReframeFunctor α) ⋙
        baerSumFunctor (S := S) (M := N) :=
  NatIso.ofComponents (fun e => baerReframeIso e.1 e.2 α)
    (by
      intro e f h
      exact Hom.baerReframe_naturality α h.1 h.2)

end CommAlgCat.FramedSquareZeroExtension
