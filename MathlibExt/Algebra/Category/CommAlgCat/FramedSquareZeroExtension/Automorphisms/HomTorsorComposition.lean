/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.Automorphisms.HomTorsor
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv

/-!
# Composition and coordinates of framed-map derivation torsors

A derivation automorphism commutes with every actual framed map between two
extensions with the same base and coefficient module. Consequently the vector
difference of composites is the sum of the vector differences, and conjugation
along a genuine framed isomorphism retains the derivation.

An actual reference map gives native affine coordinates over the residue
algebra. Changing that reference translates the coordinates by its actual
derivation difference.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory
open scoped ModuleCat.Algebra

universe v u

namespace CommAlgCat.FramedSquareZeroExtension

variable {k : Type v} [CommRing k] {S : CommAlgCat.{u} k}
  {M : ModuleCat.{u} ↥S} {e₁ e₂ e₃ : FramedSquareZeroExtension S M}

namespace Hom

/-- Derivation automorphisms commute with every actual framing-preserving map. -/
theorem derivation_naturality (h : e₁ ⟶ e₂) (d : Derivation k ↥S M.carrier) :
    ofDerivation e₁ d ≫ h = h ≫ ofDerivation e₂ d := by
  apply Hom.ext
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro x
  change h.hom.hom ((ofDerivation e₁ d).hom.hom x) =
    (ofDerivation e₂ d).hom.hom (h.hom.hom x)
  rw [ofDerivation_apply, map_add, map_framingInclusion,
    ofDerivation_apply, h.map_proj]

/-- Postcomposition retains the derivation translation of the first map. -/
theorem derivation_vadd_comp (d : Derivation k ↥S M.carrier)
    (f : e₁ ⟶ e₂) (g : e₂ ⟶ e₃) :
    (d +ᵥ f) ≫ g = d +ᵥ (f ≫ g) := by
  change (f ≫ ofDerivation e₂ d) ≫ g = (f ≫ g) ≫ ofDerivation e₃ d
  rw [Category.assoc, derivation_naturality, ← Category.assoc]

/-- Precomposition retains the target derivation translation. -/
theorem comp_derivation_vadd (d : Derivation k ↥S M.carrier)
    (f : e₁ ⟶ e₂) (g : e₂ ⟶ e₃) :
    f ≫ (d +ᵥ g) = d +ᵥ (f ≫ g) :=
  (Category.assoc f g (ofDerivation e₃ d)).symm

/-- Translating both factors adds their derivations in the actual composite. -/
theorem derivation_vadd_comp_derivation_vadd (d₁ d₂ : Derivation k ↥S M.carrier)
    (f : e₁ ⟶ e₂) (g : e₂ ⟶ e₃) :
    (d₁ +ᵥ f) ≫ (d₂ +ᵥ g) = (d₁ + d₂) +ᵥ (f ≫ g) := by
  rw [comp_derivation_vadd, derivation_vadd_comp, ← add_vadd, add_comm d₂ d₁]

/-- Vector differences of actual composites add, with the same coefficient framing. -/
theorem derivation_vsub_comp (f₁ f₂ : e₁ ⟶ e₂) (g₁ g₂ : e₂ ⟶ e₃) :
    (f₁ ≫ g₁) -ᵥ (f₂ ≫ g₂) =
      (f₁ -ᵥ f₂ : Derivation k ↥S M.carrier) + (g₁ -ᵥ g₂) := by
  have h := derivation_vadd_comp_derivation_vadd
    (f₁ -ᵥ f₂ : Derivation k ↥S M.carrier)
    (g₁ -ᵥ g₂ : Derivation k ↥S M.carrier) f₂ g₂
  rw [derivation_vsub_vadd, derivation_vsub_vadd] at h
  rw [h, derivation_vadd_vsub]

/-- A common postcomposition leaves the actual derivation difference unchanged. -/
theorem derivation_vsub_comp_right (f₁ f₂ : e₁ ⟶ e₂) (g : e₂ ⟶ e₃) :
    (f₁ ≫ g) -ᵥ (f₂ ≫ g) = (f₁ -ᵥ f₂ : Derivation k ↥S M.carrier) := by
  rw [derivation_vsub_comp, derivation_vsub_self, add_zero]

/-- A common precomposition leaves the actual derivation difference unchanged. -/
theorem derivation_vsub_comp_left (f : e₁ ⟶ e₂) (g₁ g₂ : e₂ ⟶ e₃) :
    (f ≫ g₁) -ᵥ (f ≫ g₂) = (g₁ -ᵥ g₂ : Derivation k ↥S M.carrier) := by
  rw [derivation_vsub_comp, derivation_vsub_self, zero_add]

/-- Inverting both actual maps negates their derivation difference. -/
theorem derivation_vsub_inv (f g : e₁ ⟶ e₂) :
    CategoryTheory.inv f -ᵥ CategoryTheory.inv g = -(f -ᵥ g : Derivation k ↥S M.carrier) := by
  have h := derivation_vsub_comp f g (CategoryTheory.inv f) (CategoryTheory.inv g)
  rw [IsIso.hom_inv_id, IsIso.hom_inv_id, derivation_vsub_self] at h
  exact eq_neg_of_add_eq_zero_right h.symm

/-- Reversing the two actual maps negates their vector difference. -/
theorem derivation_vsub_reverse (f g : e₁ ⟶ e₂) :
    (g -ᵥ f : Derivation k ↥S M.carrier) = -(f -ᵥ g) := by
  letI : Nonempty (e₁ ⟶ e₂) := ⟨g⟩
  exact (neg_vsub_eq_vsub_rev f g).symm

/-- Three actual map differences satisfy the native torsor cocycle identity. -/
theorem derivation_vsub_add (f g h : e₁ ⟶ e₂) :
    (f -ᵥ g : Derivation k ↥S M.carrier) + (g -ᵥ h) = f -ᵥ h := by
  letI : Nonempty (e₁ ⟶ e₂) := ⟨g⟩
  exact vsub_add_vsub_cancel f g h

/-- The unique derivation relating two maps is zero exactly when the maps agree. -/
theorem derivation_vsub_eq_zero_iff (f g : e₁ ⟶ e₂) :
    (f -ᵥ g : Derivation k ↥S M.carrier) = 0 ↔ f = g := by
  letI : Nonempty (e₁ ⟶ e₂) := ⟨g⟩
  exact vsub_eq_zero_iff_eq

/-- Translating a map adds the derivation to its coordinates at any reference. -/
theorem derivationEquivOf_vadd (g f : e₁ ⟶ e₂) (d : Derivation k ↥S M.carrier) :
    derivationEquivOf g (d +ᵥ f) = d + derivationEquivOf g f := by
  letI : Nonempty (e₁ ⟶ e₂) := ⟨g⟩
  exact vadd_vsub_assoc d f g

/-- Changing a genuine reference map translates its derivation coordinates. -/
theorem derivationEquivOf_change (g h f : e₁ ⟶ e₂) :
    derivationEquivOf h f = derivationEquivOf g f + derivationEquivOf h g := by
  exact (derivation_vsub_add f g h).symm

/-- Coordinate reconstruction is compatible with changing its actual reference. -/
theorem derivationEquivOf_symm_change (g h : e₁ ⟶ e₂)
    (d : Derivation k ↥S M.carrier) :
    (derivationEquivOf g).symm (d + derivationEquivOf g h) = d +ᵥ h := by
  change (d + (h -ᵥ g : Derivation k ↥S M.carrier)) +ᵥ g = d +ᵥ h
  rw [add_vadd, derivation_vsub_vadd]

/-- Composition of maps adds their coordinates relative to the composite reference. -/
theorem derivationEquivOf_comp (g₁ f₁ : e₁ ⟶ e₂) (g₂ f₂ : e₂ ⟶ e₃) :
    derivationEquivOf (g₁ ≫ g₂) (f₁ ≫ f₂) =
      derivationEquivOf g₁ f₁ + derivationEquivOf g₂ f₂ :=
  derivation_vsub_comp f₁ g₁ f₂ g₂

section AffineCoordinates

variable [Nonempty (e₁ ⟶ e₂)]

/-- A genuine reference identifies the native framed-map torsor with its derivation module. -/
def derivationAffineEquivOf (g : e₁ ⟶ e₂) :
    (e₁ ⟶ e₂) ≃ᵃ[↥S] Derivation k ↥S M.carrier :=
  (AffineEquiv.vaddConst ↥S g).symm

/-- Native affine coordinates retain the actual derivation difference. -/
@[simp]
theorem derivationAffineEquivOf_apply (g f : e₁ ⟶ e₂) :
    derivationAffineEquivOf g f = (f -ᵥ g : Derivation k ↥S M.carrier) := rfl

/-- Native affine reconstruction retains the actual derivation translation. -/
@[simp]
theorem derivationAffineEquivOf_symm_apply (g : e₁ ⟶ e₂)
    (d : Derivation k ↥S M.carrier) :
    (derivationAffineEquivOf g).symm d = d +ᵥ g := rfl

/-- The linear part of native affine coordinates is the identity derivation map. -/
@[simp]
theorem derivationAffineEquivOf_linear (g : e₁ ⟶ e₂) :
    (derivationAffineEquivOf g).linear =
      LinearEquiv.refl ↥S (Derivation k ↥S M.carrier) := rfl

/-- Native affine coordinates agree with the explicit-reference map equivalence. -/
theorem derivationAffineEquivOf_toEquiv (g : e₁ ⟶ e₂) :
    (derivationAffineEquivOf g).toEquiv = derivationEquivOf g := by
  apply Equiv.ext
  intro f
  rfl

end AffineCoordinates

end Hom

namespace Aut

/-- A genuine framed map induces the native conjugation equivalence on automorphisms. -/
def derivationConjugation (h : e₁ ⟶ e₂) :
    CategoryTheory.Aut e₁ ≃* CategoryTheory.Aut e₂ :=
  CategoryTheory.Aut.autMulEquivOfIso (asIso h)

/-- Native conjugation along a framed map retains the same derivation automorphism. -/
@[simp]
theorem derivationConjugation_ofDerivation (h : e₁ ⟶ e₂)
    (d : Derivation k ↥S M.carrier) :
    derivationConjugation h (ofDerivation e₁ d) = ofDerivation e₂ d := by
  apply CategoryTheory.Aut.ext
  apply Iso.ext
  change (CategoryTheory.inv h ≫ Hom.ofDerivation e₁ d) ≫ h =
    Hom.ofDerivation e₂ d
  rw [Category.assoc, Hom.derivation_naturality, ← Category.assoc,
    IsIso.inv_hom_id, Category.id_comp]

/-- Native conjugation along a framed map preserves its associated derivation. -/
@[simp]
theorem toDerivation_derivationConjugation (h : e₁ ⟶ e₂)
    (a : CategoryTheory.Aut e₁) :
    (derivationConjugation h a).toDerivation = a.toDerivation := by
  have ha : a = ofDerivation e₁ a.toDerivation := (ofDerivation_toDerivation a).symm
  rw [ha, derivationConjugation_ofDerivation, toDerivation_ofDerivation]

/-- The native automorphism-group descriptions identify framed conjugation with the identity. -/
@[simp]
theorem derivationMulEquiv_conjugation (h : e₁ ⟶ e₂)
    (a : CategoryTheory.Aut e₁) :
    derivationMulEquiv e₂ (derivationConjugation h a) = derivationMulEquiv e₁ a :=
  congrArg Multiplicative.ofAdd (toDerivation_derivationConjugation h a)

end Aut

end CommAlgCat.FramedSquareZeroExtension
