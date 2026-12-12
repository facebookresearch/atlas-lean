/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.Automorphisms.RelativeHomTorsorComposition

/-!
# The identity-coefficient bridge of actual derivation torsors

The compiled identity-coefficient equivalence between relative and ordinary
framed maps respects the actual derivation translations and vector
differences. The ordinary inverse-composite description and the relative
coefficient-pushout description therefore give the same native derivation.

Reference coordinates and their reconstructions retain this genuine map
equivalence. The compatibility is proved from actual differences of images,
without identifying different models of an extension by an assumed equality.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory
open scoped ModuleCat.Algebra

universe v u

namespace CommAlgCat.FramedSquareZeroExtension.RelativeHom

variable {k : Type v} [CommRing k] {S : CommAlgCat.{u} k}
  {M : ModuleCat.{u} ↥S} {e₁ e₂ : FramedSquareZeroExtension S M}

/-- The actual identity-coefficient bridge retains derivation translation. -/
@[simp]
theorem toHom_derivation_vadd (d : Derivation k ↥S M.carrier)
    (r : RelativeHom (LinearMap.id : M.carrier →ₗ[↥S] M.carrier) e₁ e₂) :
    (d +ᵥ r).toHom = d +ᵥ r.toHom := by
  apply Hom.ext
  rfl

/-- The reverse identity-coefficient bridge retains actual derivation translation. -/
@[simp]
theorem ofHom_derivation_vadd (d : Derivation k ↥S M.carrier) (h : e₁ ⟶ e₂) :
    ofHom (d +ᵥ h) = d +ᵥ ofHom h := by
  apply RelativeHom.ext
  rfl

/-- The native vector differences agree under the actual identity-coefficient bridge. -/
@[simp]
theorem toHom_derivation_vsub
    (f g : RelativeHom (LinearMap.id : M.carrier →ₗ[↥S] M.carrier) e₁ e₂) :
    (f.toHom -ᵥ g.toHom : Derivation k ↥S M.carrier) = f -ᵥ g := by
  apply Derivation.ext
  intro s
  obtain ⟨x, rfl⟩ := e₁.proj_surj s
  apply e₂.framingInclusion_injective
  rw [Hom.framingInclusion_derivation_vsub, framingInclusion_derivation_vsub]

/-- The reverse identity-coefficient bridge preserves native actual image differences. -/
@[simp]
theorem ofHom_derivation_vsub (f g : e₁ ⟶ e₂) :
    (ofHom f -ᵥ ofHom g : Derivation k ↥S M.carrier) = f -ᵥ g := by
  exact (toHom_derivation_vsub (ofHom f) (ofHom g)).symm

/-- Relative reference coordinates agree with ordinary coordinates under the compiled bridge. -/
@[simp]
theorem derivationEquivOf_toHom
    (g f : RelativeHom (LinearMap.id : M.carrier →ₗ[↥S] M.carrier) e₁ e₂) :
    Hom.derivationEquivOf g.toHom f.toHom = derivationEquivOf g f :=
  toHom_derivation_vsub f g

/-- Ordinary reference coordinates agree with relative coordinates under the compiled bridge. -/
@[simp]
theorem derivationEquivOf_ofHom (g f : e₁ ⟶ e₂) :
    derivationEquivOf (ofHom g) (ofHom f) = Hom.derivationEquivOf g f :=
  ofHom_derivation_vsub f g

/-- Ordinary reconstruction is the actual image of relative reconstruction. -/
@[simp]
theorem derivationEquivOf_symm_toHom
    (g : RelativeHom (LinearMap.id : M.carrier →ₗ[↥S] M.carrier) e₁ e₂)
    (d : Derivation k ↥S M.carrier) :
    ((derivationEquivOf g).symm d).toHom = (Hom.derivationEquivOf g.toHom).symm d :=
  toHom_derivation_vadd d g

/-- Relative reconstruction is the actual image of ordinary reconstruction. -/
@[simp]
theorem derivationEquivOf_symm_ofHom (g : e₁ ⟶ e₂) (d : Derivation k ↥S M.carrier) :
    ofHom ((Hom.derivationEquivOf g).symm d) = (derivationEquivOf (ofHom g)).symm d :=
  ofHom_derivation_vadd d g

end CommAlgCat.FramedSquareZeroExtension.RelativeHom
