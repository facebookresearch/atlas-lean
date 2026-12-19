/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.Automorphisms.RelativeHomTorsor

/-!
# Affine composition of relative framed extension maps

Composition of relative maps transports a derivation on the first factor by
the second factor's actual coefficient map, and adds the derivation on the
second factor. This holds for arbitrary coefficient maps, including ones that
annihilate nonzero coefficient vectors.

Consequently postcomposition and precomposition are native affine maps on the
nonempty relative-map torsors. Their linear parts are respectively native
coefficient composition and the identity on target-valued derivations.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory
open scoped ModuleCat.Algebra

universe v u

namespace CommAlgCat.FramedSquareZeroExtension.RelativeHom

variable {k : Type v} [CommRing k] {S : CommAlgCat.{u} k}
  {M N P : ModuleCat.{u} ↥S}
  {φ : M.carrier →ₗ[↥S] N.carrier} {ψ : N.carrier →ₗ[↥S] P.carrier}
  {e₁ : FramedSquareZeroExtension S M} {e₂ : FramedSquareZeroExtension S N}
  {e₃ : FramedSquareZeroExtension S P}

/-- Relative maps carry framed coefficient inclusions through their actual coefficient map. -/
theorem map_framingInclusion (r : RelativeHom φ e₁ e₂) (m : M.carrier) :
    r.hom.hom (e₁.framingInclusion m) = e₂.framingInclusion (φ m) :=
  r.map_kerIso_symm m

/-- The actual relative difference from a map to itself is zero. -/
@[simp]
theorem derivation_vsub_self (g : RelativeHom φ e₁ e₂) :
    (g -ᵥ g : Derivation k ↥S N.carrier) = 0 :=
  Hom.derivation_vsub_self (e₁.pushoutDesc φ g)

/-- Composition transports the first translation by the second coefficient map. -/
theorem derivation_vadd_comp_derivation_vadd
    (d₁ : Derivation k ↥S N.carrier) (d₂ : Derivation k ↥S P.carrier)
    (r : RelativeHom φ e₁ e₂) (s : RelativeHom ψ e₂ e₃) :
    (d₁ +ᵥ r).comp (d₂ +ᵥ s) = (ψ.compDer d₁ + d₂) +ᵥ r.comp s := by
  apply RelativeHom.ext
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro x
  change (d₂ +ᵥ s).hom.hom ((d₁ +ᵥ r).hom.hom x) =
    ((ψ.compDer d₁ + d₂) +ᵥ r.comp s).hom.hom x
  rw [derivation_vadd_apply d₂ s, (d₁ +ᵥ r).map_proj,
    derivation_vadd_apply d₁ r,
    derivation_vadd_apply (ψ.compDer d₁ + d₂) (r.comp s), map_add,
    map_framingInclusion]
  change (s.hom.hom (r.hom.hom x) + e₃.framingInclusion (ψ (d₁ (e₁.proj.hom x)))) +
      e₃.framingInclusion (d₂ (e₁.proj.hom x)) =
    s.hom.hom (r.hom.hom x) +
      e₃.framingInclusion (ψ (d₁ (e₁.proj.hom x)) + d₂ (e₁.proj.hom x))
  rw [map_add, add_assoc]

/-- A translation of the first factor is transported by the actual second coefficient map. -/
theorem derivation_vadd_comp (d : Derivation k ↥S N.carrier)
    (r : RelativeHom φ e₁ e₂) (s : RelativeHom ψ e₂ e₃) :
    (d +ᵥ r).comp s = ψ.compDer d +ᵥ r.comp s := by
  simpa only [zero_vadd, add_zero] using
    derivation_vadd_comp_derivation_vadd d (0 : Derivation k ↥S P.carrier) r s

/-- A translation of the second factor is retained by actual precomposition. -/
theorem comp_derivation_vadd (d : Derivation k ↥S P.carrier)
    (r : RelativeHom φ e₁ e₂) (s : RelativeHom ψ e₂ e₃) :
    r.comp (d +ᵥ s) = d +ᵥ r.comp s := by
  simpa only [zero_vadd, map_zero, zero_add] using
    derivation_vadd_comp_derivation_vadd (0 : Derivation k ↥S N.carrier) d r s

/-- The vector difference of relative composites retains the actual coefficient transport. -/
theorem derivation_vsub_comp (f₁ f₂ : RelativeHom φ e₁ e₂)
    (g₁ g₂ : RelativeHom ψ e₂ e₃) :
    f₁.comp g₁ -ᵥ f₂.comp g₂ =
      ψ.compDer (f₁ -ᵥ f₂ : Derivation k ↥S N.carrier) + (g₁ -ᵥ g₂) := by
  have h := derivation_vadd_comp_derivation_vadd
    (f₁ -ᵥ f₂ : Derivation k ↥S N.carrier)
    (g₁ -ᵥ g₂ : Derivation k ↥S P.carrier) f₂ g₂
  rw [derivation_vsub_vadd, derivation_vsub_vadd] at h
  rw [h, derivation_vadd_vsub]

/-- A common relative postcomposition transports vector differences by its coefficient map. -/
theorem derivation_vsub_comp_right (f₁ f₂ : RelativeHom φ e₁ e₂)
    (g : RelativeHom ψ e₂ e₃) :
    f₁.comp g -ᵥ f₂.comp g =
      ψ.compDer (f₁ -ᵥ f₂ : Derivation k ↥S N.carrier) := by
  rw [derivation_vsub_comp, derivation_vsub_self, add_zero]

/-- A common relative precomposition leaves target-valued vector differences unchanged. -/
theorem derivation_vsub_comp_left (f : RelativeHom φ e₁ e₂)
    (g₁ g₂ : RelativeHom ψ e₂ e₃) :
    f.comp g₁ -ᵥ f.comp g₂ = (g₁ -ᵥ g₂ : Derivation k ↥S P.carrier) := by
  rw [derivation_vsub_comp, derivation_vsub_self, map_zero, zero_add]

/-- Relative coordinates of composite maps obey the actual coefficient transport law. -/
theorem derivationEquivOf_comp (f₀ f : RelativeHom φ e₁ e₂)
    (g₀ g : RelativeHom ψ e₂ e₃) :
    derivationEquivOf (f₀.comp g₀) (f.comp g) =
      ψ.compDer (derivationEquivOf f₀ f) + derivationEquivOf g₀ g :=
  derivation_vsub_comp f f₀ g g₀

/-- Three relative differences satisfy the native additive torsor cocycle identity. -/
theorem derivation_vsub_add (f g h : RelativeHom φ e₁ e₂) :
    (f -ᵥ g : Derivation k ↥S N.carrier) + (g -ᵥ h) = f -ᵥ h := by
  letI : Nonempty (RelativeHom φ e₁ e₂) := ⟨g⟩
  exact vsub_add_vsub_cancel f g h

/-- Changing a genuine relative reference translates its native coordinates. -/
theorem derivationEquivOf_change (g h f : RelativeHom φ e₁ e₂) :
    derivationEquivOf h f = derivationEquivOf g f + derivationEquivOf h g :=
  (derivation_vsub_add f g h).symm

/-- Translating a relative map adds its target derivation to any reference coordinates. -/
theorem derivationEquivOf_vadd (g f : RelativeHom φ e₁ e₂)
    (d : Derivation k ↥S N.carrier) :
    derivationEquivOf g (d +ᵥ f) = d + derivationEquivOf g f := by
  letI : Nonempty (RelativeHom φ e₁ e₂) := ⟨g⟩
  exact vadd_vsub_assoc d f g

/-- Relative coordinate reconstruction is compatible with changing the actual reference. -/
theorem derivationEquivOf_symm_change (g h : RelativeHom φ e₁ e₂)
    (d : Derivation k ↥S N.carrier) :
    (derivationEquivOf g).symm (d + derivationEquivOf g h) = d +ᵥ h := by
  change (d + (h -ᵥ g : Derivation k ↥S N.carrier)) +ᵥ g = d +ᵥ h
  rw [add_vadd, derivation_vsub_vadd]

/-- Actual vector difference zero characterizes equality of two relative maps. -/
theorem derivation_vsub_eq_zero_iff (f g : RelativeHom φ e₁ e₂) :
    (f -ᵥ g : Derivation k ↥S N.carrier) = 0 ↔ f = g := by
  letI : Nonempty (RelativeHom φ e₁ e₂) := ⟨g⟩
  exact vsub_eq_zero_iff_eq

/-- Reversing two actual relative maps negates their native vector difference. -/
theorem derivation_vsub_reverse (f g : RelativeHom φ e₁ e₂) :
    (g -ᵥ f : Derivation k ↥S N.carrier) = -(f -ᵥ g) := by
  letI : Nonempty (RelativeHom φ e₁ e₂) := ⟨g⟩
  exact (neg_vsub_eq_vsub_rev f g).symm

section AffinePostcomposition

variable [Nonempty (RelativeHom φ e₁ e₂)]

/-- Actual postcomposition is a native affine map with its coefficient derivation
map as linear part. -/
def postcompAffineMap (s : RelativeHom ψ e₂ e₃) :
    letI : Nonempty (RelativeHom (ψ.comp φ) e₁ e₃) :=
      Nonempty.map (fun r : RelativeHom φ e₁ e₂ => r.comp s) inferInstance
    RelativeHom φ e₁ e₂ →ᵃ[↥S] RelativeHom (ψ.comp φ) e₁ e₃ := by
  letI : Nonempty (RelativeHom (ψ.comp φ) e₁ e₃) :=
    Nonempty.map (fun r : RelativeHom φ e₁ e₂ => r.comp s) inferInstance
  exact
    { toFun := fun r => r.comp s
      linear := ψ.compDer
      map_vadd' := fun r d => derivation_vadd_comp d r s }

/-- The native affine postcomposition has its literal relative-map value. -/
@[simp]
theorem postcompAffineMap_apply (s : RelativeHom ψ e₂ e₃) (r : RelativeHom φ e₁ e₂) :
    (postcompAffineMap s).toFun r = r.comp s := rfl

/-- The native affine postcomposition retains the actual second coefficient map. -/
@[simp]
theorem postcompAffineMap_linear (s : RelativeHom ψ e₂ e₃) :
    (postcompAffineMap (φ := φ) (e₁ := e₁) s).linear = ψ.compDer := rfl

end AffinePostcomposition

section AffinePrecomposition

variable [Nonempty (RelativeHom ψ e₂ e₃)]

/-- Actual precomposition is a native affine map with identity target-valued linear part. -/
def precompAffineMap (r : RelativeHom φ e₁ e₂) :
    letI : Nonempty (RelativeHom (ψ.comp φ) e₁ e₃) :=
      Nonempty.map (fun s : RelativeHom ψ e₂ e₃ => r.comp s) inferInstance
    RelativeHom ψ e₂ e₃ →ᵃ[↥S] RelativeHom (ψ.comp φ) e₁ e₃ := by
  letI : Nonempty (RelativeHom (ψ.comp φ) e₁ e₃) :=
    Nonempty.map (fun s : RelativeHom ψ e₂ e₃ => r.comp s) inferInstance
  exact
    { toFun := fun s => r.comp s
      linear := LinearMap.id
      map_vadd' := fun s d => comp_derivation_vadd d r s }

/-- The native affine precomposition has its literal relative-map value. -/
@[simp]
theorem precompAffineMap_apply (r : RelativeHom φ e₁ e₂) (s : RelativeHom ψ e₂ e₃) :
    (precompAffineMap r).toFun s = r.comp s := rfl

/-- Its linear part is the identity on target-valued native derivations. -/
@[simp]
theorem precompAffineMap_linear (r : RelativeHom φ e₁ e₂) :
    (precompAffineMap (ψ := ψ) (e₃ := e₃) r).linear =
      (LinearMap.id : Derivation k ↥S P.carrier →ₗ[↥S] Derivation k ↥S P.carrier) := rfl

end AffinePrecomposition

end CommAlgCat.FramedSquareZeroExtension.RelativeHom
