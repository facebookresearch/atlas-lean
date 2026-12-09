/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.BaerFunctor
public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.Automorphisms.IdentityCoefficientTorsor

/-!
# Derivation translations of actual Baer maps

The quotient of a pair of framed kernel elements is the framing inclusion of
their sum. This literal kernel calculation shows that the actual Baer map of
two relative derivation translations is the translation by their sum.

Consequently the actual vector difference of two Baer maps is the sum of the
two vector differences. The coefficient map may be arbitrary and the
coefficient module may be nonflat. The ground ring retains its independent
universe.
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

/-- A pair of actual framed kernel elements lies in the common-projection fiber. -/
def baerFramingPair (e₁ e₂ : FramedSquareZeroExtension S M) (m₁ m₂ : M.carrier) :
    e₁.baerFiber e₂ :=
  ⟨(e₁.framingInclusion m₁, e₂.framingInclusion m₂), by
    change e₁.proj.hom (e₁.framingInclusion m₁) = e₂.proj.hom (e₂.framingInclusion m₂)
    rw [proj_framingInclusion, proj_framingInclusion]⟩

/-- The kernel pair retains both actual framing-inclusion values. -/
@[simp]
theorem baerFramingPair_val (e₁ e₂ : FramedSquareZeroExtension S M) (m₁ m₂ : M.carrier) :
    (baerFramingPair e₁ e₂ m₁ m₂).val =
      (e₁.framingInclusion m₁, e₂.framingInclusion m₂) := rfl

/-- The actual common projection vanishes on the pair of framed kernel elements. -/
@[simp]
theorem baerFramingPair_proj (e₁ e₂ : FramedSquareZeroExtension S M) (m₁ m₂ : M.carrier) :
    e₁.baerFiberProj e₂ (baerFramingPair e₁ e₂ m₁ m₂) = 0 :=
  proj_framingInclusion e₁ m₁

/-- The literal framed pair as an element of the actual fiber kernel. -/
def baerKernelPair (e₁ e₂ : FramedSquareZeroExtension S M) (m₁ m₂ : M.carrier) :
    RingHom.ker (e₁.baerFiberProj e₂).toRingHom :=
  ⟨baerFramingPair e₁ e₂ m₁ m₂, baerFramingPair_proj e₁ e₂ m₁ m₂⟩

/-- Both actual kernel coordinates of the framed pair are its specified coefficients. -/
@[simp]
theorem baerKernelPair_coordinates (e₁ e₂ : FramedSquareZeroExtension S M)
    (m₁ m₂ : M.carrier) :
    e₁.baerFiberKernelAddEquiv e₂ (baerKernelPair e₁ e₂ m₁ m₂) = (m₁, m₂) := by
  apply Prod.ext
  · change e₁.kerIso (e₁.kerIso.symm m₁) = m₁
    exact e₁.kerIso.apply_symm_apply m₁
  · change e₂.kerIso (e₂.kerIso.symm m₂) = m₂
    exact e₂.kerIso.apply_symm_apply m₂

/-- The actual quotient of a kernel pair is the framing inclusion of its sum. -/
@[simp]
theorem baerQuotientMk_framingPair (e₁ e₂ : FramedSquareZeroExtension S M)
    (m₁ m₂ : M.carrier) :
    baerQuotientMk e₁ e₂ (baerFramingPair e₁ e₂ m₁ m₂) =
      (e₁.baerSumRep e₂).framingInclusion (m₁ + m₂) := by
  have h : e₁.baerKernelMap e₂ (baerKernelPair e₁ e₂ m₁ m₂) =
      (e₁.baerSumRep e₂).kerIso.symm (m₁ + m₂) := by
    apply (e₁.baerSumRep e₂).kerIso.injective
    rw [e₁.baerSumRep_kerIso_map e₂, baerKernelPair_coordinates,
      LinearEquiv.apply_symm_apply]
  exact congrArg Subtype.val h

namespace RelativeHom

variable {φ : M.carrier →ₗ[↥S] N.carrier}
  {e₁ e₂ : FramedSquareZeroExtension S M} {f₁ f₂ : FramedSquareZeroExtension S N}

/-- The two actual translated images differ from the original fiber map by its kernel pair. -/
theorem baerFiberMap_derivation_vadd (d₁ d₂ : Derivation k ↥S N.carrier)
    (h₁ : RelativeHom φ e₁ f₁) (h₂ : RelativeHom φ e₂ f₂) (x : e₁.baerFiber e₂) :
    baerFiberMap (d₁ +ᵥ h₁) (d₂ +ᵥ h₂) x = baerFiberMap h₁ h₂ x +
      baerFramingPair f₁ f₂ (d₁ (e₁.baerFiberProj e₂ x)) (d₂ (e₁.baerFiberProj e₂ x)) := by
  apply Subtype.ext
  apply Prod.ext
  · exact derivation_vadd_apply d₁ h₁ x.val.1
  · change (d₂ +ᵥ h₂).hom.hom x.val.2 = h₂.hom.hom x.val.2 +
      f₂.framingInclusion (d₂ (e₁.proj.hom x.val.1))
    rw [x.property]
    exact derivation_vadd_apply d₂ h₂ x.val.2

/-- The actual Baer map of two relative translations is translation by their native sum. -/
theorem baerSumRep_derivation_vadd (d₁ d₂ : Derivation k ↥S N.carrier)
    (h₁ : RelativeHom φ e₁ f₁) (h₂ : RelativeHom φ e₂ f₂) :
    (d₁ +ᵥ h₁).baerSumRep (d₂ +ᵥ h₂) = (d₁ + d₂) +ᵥ h₁.baerSumRep h₂ := by
  apply baerSumRep_hom_ext
  intro x
  have h := congrArg (baerQuotientMk f₁ f₂) (baerFiberMap_derivation_vadd d₁ d₂ h₁ h₂ x)
  simpa only [baerSumRep_apply_mk, derivation_vadd_apply, baerQuotientMk_proj,
    map_add, baerQuotientMk_framingPair] using h

/-- The actual vector difference of two relative Baer maps is the sum of both differences. -/
theorem baerSumRep_derivation_vsub (h₁ i₁ : RelativeHom φ e₁ f₁)
    (h₂ i₂ : RelativeHom φ e₂ f₂) :
    (h₁.baerSumRep h₂ -ᵥ i₁.baerSumRep i₂ : Derivation k ↥S N.carrier) =
      (h₁ -ᵥ i₁) + (h₂ -ᵥ i₂) := by
  have h := baerSumRep_derivation_vadd
    (h₁ -ᵥ i₁ : Derivation k ↥S N.carrier) (h₂ -ᵥ i₂ : Derivation k ↥S N.carrier) i₁ i₂
  rw [derivation_vsub_vadd, derivation_vsub_vadd] at h
  rw [h, derivation_vadd_vsub]

/-- Actual reference coordinates of relative Baer maps add in the target derivation module. -/
theorem derivationEquivOf_baerSumRep (i₁ h₁ : RelativeHom φ e₁ f₁)
    (i₂ h₂ : RelativeHom φ e₂ f₂) :
    derivationEquivOf (i₁.baerSumRep i₂) (h₁.baerSumRep h₂) =
      derivationEquivOf i₁ h₁ + derivationEquivOf i₂ h₂ :=
  baerSumRep_derivation_vsub h₁ i₁ h₂ i₂

/-- Reconstruction of both actual reference maps adds their native derivation coordinates. -/
theorem derivationEquivOf_symm_baerSumRep (i₁ : RelativeHom φ e₁ f₁)
    (i₂ : RelativeHom φ e₂ f₂) (d₁ d₂ : Derivation k ↥S N.carrier) :
    ((derivationEquivOf i₁).symm d₁).baerSumRep ((derivationEquivOf i₂).symm d₂) =
      (derivationEquivOf (i₁.baerSumRep i₂)).symm (d₁ + d₂) :=
  baerSumRep_derivation_vadd d₁ d₂ i₁ i₂

end RelativeHom

namespace Hom

variable {e₁ e₂ f₁ f₂ : FramedSquareZeroExtension S M}

/-- The actual framed Baer map adds the two native derivation translations. -/
theorem baerSumMap_derivation_vadd (d₁ d₂ : Derivation k ↥S M.carrier)
    (h₁ : e₁ ⟶ f₁) (h₂ : e₂ ⟶ f₂) :
    baerSumMap (d₁ +ᵥ h₁) (d₂ +ᵥ h₂) = (d₁ + d₂) +ᵥ baerSumMap h₁ h₂ := by
  apply Hom.ext
  have h := RelativeHom.baerSumRep_derivation_vadd d₁ d₂
    (RelativeHom.ofHom h₁) (RelativeHom.ofHom h₂)
  rw [← RelativeHom.ofHom_derivation_vadd, ← RelativeHom.ofHom_derivation_vadd] at h
  exact congrArg RelativeHom.hom h

/-- Actual framed Baer-map differences add in the common native derivation module. -/
theorem baerSumMap_derivation_vsub (h₁ i₁ : e₁ ⟶ f₁) (h₂ i₂ : e₂ ⟶ f₂) :
    (baerSumMap h₁ h₂ -ᵥ baerSumMap i₁ i₂ : Derivation k ↥S M.carrier) =
      (h₁ -ᵥ i₁) + (h₂ -ᵥ i₂) := by
  have h := baerSumMap_derivation_vadd
    (h₁ -ᵥ i₁ : Derivation k ↥S M.carrier) (h₂ -ᵥ i₂ : Derivation k ↥S M.carrier) i₁ i₂
  rw [derivation_vsub_vadd, derivation_vsub_vadd] at h
  rw [h, derivation_vadd_vsub]

/-- Actual reference coordinates of framed Baer maps add. -/
theorem derivationEquivOf_baerSumMap (i₁ h₁ : e₁ ⟶ f₁) (i₂ h₂ : e₂ ⟶ f₂) :
    derivationEquivOf (baerSumMap i₁ i₂) (baerSumMap h₁ h₂) =
      derivationEquivOf i₁ h₁ + derivationEquivOf i₂ h₂ :=
  baerSumMap_derivation_vsub h₁ i₁ h₂ i₂

/-- Two actual derivation automorphisms induce their sum on the actual Baer representative. -/
@[simp]
theorem baerSumMap_ofDerivation (e₁ e₂ : FramedSquareZeroExtension S M)
    (d₁ d₂ : Derivation k ↥S M.carrier) :
    baerSumMap (ofDerivation e₁ d₁) (ofDerivation e₂ d₂) =
      ofDerivation (e₁.baerSumRep e₂) (d₁ + d₂) := by
  have h := baerSumMap_derivation_vadd d₁ d₂ (𝟙 e₁) (𝟙 e₂)
  simpa only [derivation_vadd_eq, Category.id_comp, baerSumMap_id] using h

/-- The existing endomorphism derivation of the actual Baer map is the sum of both derivations. -/
@[simp]
theorem toDerivation_baerSumMap {e₁ e₂ : FramedSquareZeroExtension S M}
    (h₁ : e₁ ⟶ e₁) (h₂ : e₂ ⟶ e₂) :
    (baerSumMap h₁ h₂).toDerivation = h₁.toDerivation + h₂.toDerivation := by
  have h := baerSumMap_ofDerivation e₁ e₂ h₁.toDerivation h₂.toDerivation
  rw [ofDerivation_toDerivation, ofDerivation_toDerivation] at h
  rw [h, toDerivation_ofDerivation]

end Hom

end CommAlgCat.FramedSquareZeroExtension
