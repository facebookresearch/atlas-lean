/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.BaerDerivations

/-!
# The actual symmetry of the Baer bifunctor

Swapping the two original algebra coordinates preserves the actual Baer fiber
and its antidiagonal ideal. The resulting explicit quotient map is a framed
map, and swapping twice is the identity. This gives a canonical framed
isomorphism with its actual inverse, rather than choosing an isomorphism from
the existing equivalence proposition.

The symmetry is natural in actual relative maps over a common coefficient map
and in actual framed maps. It retains the native derivation sum.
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

/-- The native product commutation restricts to the actual common-projection fibers. -/
def baerSwapFiber (e₁ e₂ : FramedSquareZeroExtension S M) :
    e₁.baerFiber e₂ →ₐ[k] e₂.baerFiber e₁ :=
  (((AlgEquiv.ofRingEquiv
    (f := (RingEquiv.prodComm : (↥e₁.E × ↥e₂.E) ≃+* (↥e₂.E × ↥e₁.E)))
    (fun _ => rfl) : (↥e₁.E × ↥e₂.E) ≃ₐ[k] (↥e₂.E × ↥e₁.E)).toAlgHom).comp
      (e₁.baerFiber e₂).val).codRestrict (e₂.baerFiber e₁) (fun x => by
        change e₂.proj.hom x.val.2 = e₁.proj.hom x.val.1
        exact x.property.symm)

/-- The actual fiber symmetry swaps precisely the two original coordinates. -/
@[simp]
theorem baerSwapFiber_val (e₁ e₂ : FramedSquareZeroExtension S M) (x : e₁.baerFiber e₂) :
    (baerSwapFiber e₁ e₂ x).val = (x.val.2, x.val.1) := rfl

/-- Swapping the actual common-projection coordinates retains that projection. -/
theorem baerSwapFiber_proj (e₁ e₂ : FramedSquareZeroExtension S M) (x : e₁.baerFiber e₂) :
    e₂.baerFiberProj e₁ (baerSwapFiber e₁ e₂ x) = e₁.baerFiberProj e₂ x :=
  x.property.symm

/-- The actual kernel pair map induced by swapping the original algebra coordinates. -/
def baerSwapKernel (e₁ e₂ : FramedSquareZeroExtension S M)
    (x : RingHom.ker (e₁.baerFiberProj e₂).toRingHom) :
    RingHom.ker (e₂.baerFiberProj e₁).toRingHom :=
  ⟨baerSwapFiber e₁ e₂ x.val, (baerSwapFiber_proj e₁ e₂ x.val).trans x.property⟩

/-- The actual fiber-kernel framing sum is retained by the swap. -/
theorem baerSwapKernel_sum (e₁ e₂ : FramedSquareZeroExtension S M)
    (x : RingHom.ker (e₁.baerFiberProj e₂).toRingHom) :
    e₂.baerFiberKernelSum e₁ (baerSwapKernel e₁ e₂ x) = e₁.baerFiberKernelSum e₂ x := by
  rw [e₂.baerFiberKernelSum_apply e₁, e₁.baerFiberKernelSum_apply e₂]
  change (e₁.baerFiberKernelAddEquiv e₂ x).2 + (e₁.baerFiberKernelAddEquiv e₂ x).1 = _
  exact add_comm _ _

/-- The literal fiber swap sends the actual antidiagonal ideal into the target ideal. -/
theorem baerSwapFiber_ideal (e₁ e₂ : FramedSquareZeroExtension S M)
    (x : e₁.baerFiber e₂) (hx : x ∈ e₁.baerIdeal e₂) :
    baerSwapFiber e₁ e₂ x ∈ e₂.baerIdeal e₁ := by
  obtain ⟨hx₀, hxsum⟩ := (e₁.mem_baerIdeal e₂ x).mp hx
  refine (e₂.mem_baerIdeal e₁ (baerSwapFiber e₁ e₂ x)).mpr
    ⟨(baerSwapFiber_proj e₁ e₂ x).trans hx₀, ?_⟩
  change e₂.baerFiberKernelSum e₁ (baerSwapKernel e₁ e₂ ⟨x, hx₀⟩) = 0
  rw [baerSwapKernel_sum, hxsum]

/-- The actual quotient algebra map induced by swapping the original coordinates. -/
def baerSwapAlgebra (e₁ e₂ : FramedSquareZeroExtension S M) :
    ↥(e₁.baerSumRep e₂).E →ₐ[k] ↥(e₂.baerSumRep e₁).E :=
  Ideal.Quotient.liftₐ (e₁.baerIdeal e₂)
    ((baerQuotientMk e₂ e₁).comp (baerSwapFiber e₁ e₂))
    (fun x hx => Ideal.Quotient.eq_zero_iff_mem.mpr (baerSwapFiber_ideal e₁ e₂ x hx))

/-- The actual quotient symmetry has its literal fiber representative formula. -/
@[simp]
theorem baerSwapAlgebra_mk (e₁ e₂ : FramedSquareZeroExtension S M) (x : e₁.baerFiber e₂) :
    baerSwapAlgebra e₁ e₂ (baerQuotientMk e₁ e₂ x) =
      baerQuotientMk e₂ e₁ (baerSwapFiber e₁ e₂ x) := rfl

/-- The explicit coordinate swap gives an actual framing-preserving Baer map. -/
def baerSwapHom (e₁ e₂ : FramedSquareZeroExtension S M) :
    e₁.baerSumRep e₂ ⟶ e₂.baerSumRep e₁ where
  hom := CommAlgCat.ofHom (baerSwapAlgebra e₁ e₂)
  comm := by
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro y
    obtain ⟨x, rfl⟩ := baerQuotientMk_surjective e₁ e₂ y
    rw [baerSwapAlgebra_mk, baerQuotientMk_proj, baerQuotientMk_proj]
    exact baerSwapFiber_proj e₁ e₂ x
  frame x hx := by
    obtain ⟨z, rfl⟩ := e₁.baerKernelMap_surjective e₂ x
    have hsub : (⟨baerSwapAlgebra e₁ e₂ (e₁.baerKernelMap e₂ z).val, hx⟩ :
        (e₂.baerSumRep e₁).ker) = e₂.baerKernelMap e₁ (baerSwapKernel e₁ e₂ z) :=
      Subtype.ext rfl
    rw [hsub, e₂.baerSumRep_kerIso_map e₁, e₁.baerSumRep_kerIso_map e₂]
    change (e₁.baerFiberKernelAddEquiv e₂ z).2 + (e₁.baerFiberKernelAddEquiv e₂ z).1 = _
    exact add_comm _ _

/-- The actual framed swap retains the explicit quotient representative map. -/
@[simp]
theorem baerSwapHom_mk (e₁ e₂ : FramedSquareZeroExtension S M) (x : e₁.baerFiber e₂) :
    (baerSwapHom e₁ e₂).hom.hom (baerQuotientMk e₁ e₂ x) =
      baerQuotientMk e₂ e₁ (baerSwapFiber e₁ e₂ x) := rfl

/-- Swapping the two actual Baer coordinates twice is the identity framed map. -/
theorem baerSwapHom_comp (e₁ e₂ : FramedSquareZeroExtension S M) :
    baerSwapHom e₁ e₂ ≫ baerSwapHom e₂ e₁ = 𝟙 (e₁.baerSumRep e₂) := by
  apply Hom.baerSumMap_ext
  intro x
  change (baerSwapHom e₂ e₁).hom.hom
    ((baerSwapHom e₁ e₂).hom.hom (baerQuotientMk e₁ e₂ x)) = baerQuotientMk e₁ e₂ x
  have hx : baerSwapFiber e₂ e₁ (baerSwapFiber e₁ e₂ x) = x := Subtype.ext rfl
  simpa only [baerSwapHom_mk] using congrArg (baerQuotientMk e₁ e₂) hx

/-- The actual coordinate symmetry is a canonical framed isomorphism with its explicit swap inverse. -/
def baerSwapIso (e₁ e₂ : FramedSquareZeroExtension S M) : e₁.baerSumRep e₂ ≅ e₂.baerSumRep e₁ where
  hom := baerSwapHom e₁ e₂
  inv := baerSwapHom e₂ e₁
  hom_inv_id := baerSwapHom_comp e₁ e₂
  inv_hom_id := baerSwapHom_comp e₂ e₁

namespace RelativeHom

variable {φ : M.carrier →ₗ[↥S] N.carrier}
  {e₁ e₂ : FramedSquareZeroExtension S M} {f₁ f₂ : FramedSquareZeroExtension S N}

/-- The actual Baer symmetry is natural in both relative maps over a common coefficient map. -/
theorem baerSwap_naturality (h₁ : RelativeHom φ e₁ f₁) (h₂ : RelativeHom φ e₂ f₂) :
    (ofHom (baerSwapHom e₁ e₂)).comp (h₂.baerSumRep h₁) =
      (h₁.baerSumRep h₂).comp (ofHom (baerSwapHom f₁ f₂)) := by
  apply baerSumRep_hom_ext
  intro x
  change (h₂.baerSumRep h₁).hom.hom
      ((baerSwapHom e₁ e₂).hom.hom (baerQuotientMk e₁ e₂ x)) =
    (baerSwapHom f₁ f₂).hom.hom ((h₁.baerSumRep h₂).hom.hom (baerQuotientMk e₁ e₂ x))
  have hx : baerFiberMap h₂ h₁ (baerSwapFiber e₁ e₂ x) =
      baerSwapFiber f₁ f₂ (baerFiberMap h₁ h₂ x) := Subtype.ext rfl
  simpa only [baerSumRep_apply_mk, baerSwapHom_mk] using
    congrArg (baerQuotientMk f₂ f₁) hx

end RelativeHom

namespace Hom

variable {e₁ e₂ f₁ f₂ : FramedSquareZeroExtension S M}

/-- The actual Baer symmetry is natural in the original pair of framed algebra maps. -/
theorem baerSwap_naturality (h₁ : e₁ ⟶ f₁) (h₂ : e₂ ⟶ f₂) :
    baerSumMap h₁ h₂ ≫ baerSwapHom f₁ f₂ = baerSwapHom e₁ e₂ ≫ baerSumMap h₂ h₁ := by
  apply Hom.ext
  exact (congrArg RelativeHom.hom
    (RelativeHom.baerSwap_naturality (RelativeHom.ofHom h₁) (RelativeHom.ofHom h₂))).symm

/-- The actual symmetry retains the sum of the two native derivation automorphisms. -/
theorem baerSwap_derivation_naturality (e₁ e₂ : FramedSquareZeroExtension S M)
    (d₁ d₂ : Derivation k ↥S M.carrier) :
    baerSumMap (ofDerivation e₁ d₁) (ofDerivation e₂ d₂) ≫ baerSwapHom e₁ e₂ =
      baerSwapHom e₁ e₂ ≫ baerSumMap (ofDerivation e₂ d₂) (ofDerivation e₁ d₁) :=
  baerSwap_naturality _ _

end Hom

/-- The explicit Baer symmetry is a native natural isomorphism of the two variable orders. -/
def baerSumFunctorSymmetry :
    baerSumFunctor (S := S) (M := M) ≅
      CategoryTheory.Prod.swap (FramedSquareZeroExtension S M) (FramedSquareZeroExtension S M) ⋙
        baerSumFunctor (S := S) (M := M) :=
  NatIso.ofComponents (fun e => baerSwapIso e.1 e.2)
    (by
      intro e f h
      exact Hom.baerSwap_naturality h.1 h.2)

end CommAlgCat.FramedSquareZeroExtension
