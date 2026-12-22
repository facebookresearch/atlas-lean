/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.Automorphisms.HomTorsorComposition
public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.Automorphisms.Naturality

/-!
# Naturality of actual framed-map derivation torsors

Coefficient pushout and algebra pullback preserve the actual derivation
translations of framed maps. Their vector differences are transported by the
native coefficient-composition and algebra-precomposition derivation maps.
Reference coordinates therefore commute with these functors.

On nonempty map spaces the functors are native affine maps, with the native
derivation maps as their linear parts. The nonempty target space is supplied
by the image of an actual source map, rather than assumed separately.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory
open scoped ModuleCat.Algebra

universe v u

namespace CommAlgCat.FramedSquareZeroExtension.Hom

variable {k : Type v} [CommRing k] {S S' : CommAlgCat.{u} k}
  {M N : ModuleCat.{u} ↥S} {e₁ e₂ : FramedSquareZeroExtension S M}

/-- Coefficient pushout transports actual translations by native coefficient composition. -/
@[simp]
theorem derivation_vadd_pushout (φ : M.carrier →ₗ[↥S] N.carrier)
    (d : Derivation k ↥S M.carrier) (h : e₁ ⟶ e₂) :
    (pushoutFunctor φ).map (d +ᵥ h) =
      φ.compDer d +ᵥ (pushoutFunctor φ).map h := by
  change (pushoutFunctor φ).map (h ≫ ofDerivation e₂ d) =
    (pushoutFunctor φ).map h ≫ ofDerivation (e₂.pushout φ) (φ.compDer d)
  rw [(pushoutFunctor φ).map_comp, pushout_ofDerivation]

/-- Coefficient pushout transports actual vector differences by the native coefficient map. -/
@[simp]
theorem derivation_vsub_pushout (φ : M.carrier →ₗ[↥S] N.carrier)
    (f g : e₁ ⟶ e₂) :
    (pushoutFunctor φ).map f -ᵥ (pushoutFunctor φ).map g =
      φ.compDer (f -ᵥ g : Derivation k ↥S M.carrier) := by
  have h := congrArg (fun q : e₁ ⟶ e₂ => (pushoutFunctor φ).map q)
    (derivation_vsub_vadd f g)
  rw [derivation_vadd_pushout] at h
  have hv := congrArg (fun q : e₁.pushout φ ⟶ e₂.pushout φ =>
    (q -ᵥ (pushoutFunctor φ).map g : Derivation k ↥S N.carrier)) h
  rw [derivation_vadd_vsub] at hv
  exact hv.symm

/-- Coefficient pushout retains reference coordinates through native coefficient composition. -/
@[simp]
theorem derivationEquivOf_pushout (φ : M.carrier →ₗ[↥S] N.carrier)
    (g f : e₁ ⟶ e₂) :
    derivationEquivOf ((pushoutFunctor φ).map g) ((pushoutFunctor φ).map f) =
      φ.compDer (derivationEquivOf g f) :=
  derivation_vsub_pushout φ f g

/-- Coefficient pushout carries coordinate reconstruction to actual target reconstruction. -/
theorem derivationEquivOf_symm_pushout (φ : M.carrier →ₗ[↥S] N.carrier)
    (g : e₁ ⟶ e₂) (d : Derivation k ↥S M.carrier) :
    (pushoutFunctor φ).map ((derivationEquivOf g).symm d) =
      (derivationEquivOf ((pushoutFunctor φ).map g)).symm (φ.compDer d) :=
  derivation_vadd_pushout φ d g

/-- An actual source map supplies a nonempty pushed-out map space. -/
theorem pushout_hom_nonempty (φ : M.carrier →ₗ[↥S] N.carrier) :
    Nonempty (e₁ ⟶ e₂) → Nonempty (e₁.pushout φ ⟶ e₂.pushout φ) :=
  Nonempty.map (fun h : e₁ ⟶ e₂ => (pushoutFunctor φ).map h)

/-- Algebra pullback transports translations by the native algebra-precomposition map. -/
@[simp]
theorem derivation_vadd_basePullback (a : S' ⟶ S)
    (d : Derivation k ↥S M.carrier) (h : e₁ ⟶ e₂) :
    (basePullbackFunctor a).map (d +ᵥ h) =
      basePullbackDerivation a d +ᵥ (basePullbackFunctor a).map h := by
  change (basePullbackFunctor a).map (h ≫ ofDerivation e₂ d) =
    (basePullbackFunctor a).map h ≫
      ofDerivation (e₂.basePullback a) (basePullbackDerivation a d)
  rw [(basePullbackFunctor a).map_comp, basePullback_ofDerivation]

/-- Algebra pullback transports literal vector differences with restricted coefficients. -/
@[simp]
theorem derivation_vsub_basePullback (a : S' ⟶ S) (f g : e₁ ⟶ e₂) :
    (basePullbackFunctor a).map f -ᵥ (basePullbackFunctor a).map g =
      basePullbackDerivation a (f -ᵥ g : Derivation k ↥S M.carrier) := by
  have h := congrArg (fun q : e₁ ⟶ e₂ => (basePullbackFunctor a).map q)
    (derivation_vsub_vadd f g)
  rw [derivation_vadd_basePullback] at h
  have hv := congrArg (fun q : e₁.basePullback a ⟶ e₂.basePullback a =>
    (q -ᵥ (basePullbackFunctor a).map g :
      Derivation k ↥S' ((ModuleCat.restrictScalars a.hom.toRingHom).obj M).carrier)) h
  rw [derivation_vadd_vsub] at hv
  exact hv.symm

/-- Algebra pullback retains the actual reference-coordinate equivalence. -/
@[simp]
theorem derivationEquivOf_basePullback (a : S' ⟶ S) (g f : e₁ ⟶ e₂) :
    derivationEquivOf ((basePullbackFunctor a).map g) ((basePullbackFunctor a).map f) =
      basePullbackDerivation a (derivationEquivOf g f) :=
  derivation_vsub_basePullback a f g

/-- Algebra pullback transports coordinate reconstruction by its native derivation map. -/
theorem derivationEquivOf_symm_basePullback (a : S' ⟶ S)
    (g : e₁ ⟶ e₂) (d : Derivation k ↥S M.carrier) :
    (basePullbackFunctor a).map ((derivationEquivOf g).symm d) =
      (derivationEquivOf ((basePullbackFunctor a).map g)).symm
        (basePullbackDerivation a d) :=
  derivation_vadd_basePullback a d g

/-- An actual source map supplies a nonempty algebra-pullback map space. -/
theorem basePullback_hom_nonempty (a : S' ⟶ S) :
    Nonempty (e₁ ⟶ e₂) → Nonempty (e₁.basePullback a ⟶ e₂.basePullback a) :=
  Nonempty.map (fun h : e₁ ⟶ e₂ => (basePullbackFunctor a).map h)

section AffineTransport

variable [Nonempty (e₁ ⟶ e₂)]

/-- Coefficient pushout is a native residue-algebra affine map on nonempty map torsors. -/
def pushoutAffineMap (φ : M.carrier →ₗ[↥S] N.carrier) :
    letI : Nonempty (e₁.pushout φ ⟶ e₂.pushout φ) := pushout_hom_nonempty φ inferInstance
    (e₁ ⟶ e₂) →ᵃ[↥S] (e₁.pushout φ ⟶ e₂.pushout φ) := by
  letI : Nonempty (e₁.pushout φ ⟶ e₂.pushout φ) := pushout_hom_nonempty φ inferInstance
  exact
    { toFun := fun h => (pushoutFunctor φ).map h
      linear := φ.compDer
      map_vadd' := fun h d => derivation_vadd_pushout φ d h }

/-- The native affine coefficient pushout retains the actual functor map. -/
@[simp]
theorem pushoutAffineMap_apply (φ : M.carrier →ₗ[↥S] N.carrier) (h : e₁ ⟶ e₂) :
    (pushoutAffineMap φ).toFun h = (pushoutFunctor φ).map h := rfl

/-- The linear part of the native affine coefficient pushout is native coefficient composition. -/
@[simp]
theorem pushoutAffineMap_linear (φ : M.carrier →ₗ[↥S] N.carrier) :
    (pushoutAffineMap (e₁ := e₁) (e₂ := e₂) φ).linear = φ.compDer := rfl

/-- Algebra pullback is a native ground-ring affine map with exact restricted coefficients. -/
def basePullbackAffineMap (a : S' ⟶ S) :
    letI : Nonempty (e₁.basePullback a ⟶ e₂.basePullback a) :=
      basePullback_hom_nonempty a inferInstance
    (e₁ ⟶ e₂) →ᵃ[k] (e₁.basePullback a ⟶ e₂.basePullback a) := by
  letI : Nonempty (e₁.basePullback a ⟶ e₂.basePullback a) :=
    basePullback_hom_nonempty a inferInstance
  exact
    { toFun := fun h => (basePullbackFunctor a).map h
      linear := basePullbackDerivation a
      map_vadd' := fun h d => derivation_vadd_basePullback a d h }

/-- The native affine algebra pullback retains the actual functor map. -/
@[simp]
theorem basePullbackAffineMap_apply (a : S' ⟶ S) (h : e₁ ⟶ e₂) :
    (basePullbackAffineMap a).toFun h = (basePullbackFunctor a).map h := rfl

/-- Its linear part is the native derivation precomposition with restricted coefficients. -/
@[simp]
theorem basePullbackAffineMap_linear (a : S' ⟶ S) :
    (basePullbackAffineMap (e₁ := e₁) (e₂ := e₂) a).linear =
      basePullbackDerivation (M := M) a := rfl

end AffineTransport

end CommAlgCat.FramedSquareZeroExtension.Hom
