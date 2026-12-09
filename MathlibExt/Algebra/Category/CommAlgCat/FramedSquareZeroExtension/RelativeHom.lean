/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.Morphisms
public import Mathlib.Algebra.Module.LinearMap.Basic

/-!
# Framed extension maps over a coefficient linear map

A map from an extension framed by M to one framed by N has an actual
algebra map over the fixed base. Its kernel framing square commutes with
the specified linear map from M to N. This coefficient map may have a
kernel or a proper image.

The actual algebra map induces a base-linear kernel map. Identities and
composition retain both the algebra and coefficient maps. At the identity
coefficient map, these relative maps recover the existing framed maps.
The scalar base ring remains in an independent universe, as in the
framed-extension foundation.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory

universe v u

namespace CommAlgCat.FramedSquareZeroExtension

variable {k : Type v} [CommRing k] {S : CommAlgCat.{u} k}
variable {M N P Q : ModuleCat.{u} ↥S}

/-- An actual extension map over a specified, possibly noninvertible coefficient map. -/
structure RelativeHom (φ : M.carrier →ₗ[↥S] N.carrier)
    (e₁ : FramedSquareZeroExtension S M) (e₂ : FramedSquareZeroExtension S N) where
  /-- The algebra map between the extending algebras. -/
  hom : e₁.E ⟶ e₂.E
  /-- Compatibility with the projections to the fixed base algebra. -/
  comm : hom ≫ e₂.proj = e₁.proj
  /-- The actual kernel framing square commutes with the coefficient map. -/
  frame : ∀ (x : ↥e₁.ker) (hx : hom x.val ∈ e₂.ker),
    e₂.kerIso ⟨hom x.val, hx⟩ = φ (e₁.kerIso x)

namespace RelativeHom

variable {φ : M.carrier →ₗ[↥S] N.carrier}
variable {ψ : N.carrier →ₗ[↥S] P.carrier}
variable {χ : P.carrier →ₗ[↥S] Q.carrier}
variable {e₁ : FramedSquareZeroExtension S M} {e₂ : FramedSquareZeroExtension S N}
variable {e₃ : FramedSquareZeroExtension S P} {e₄ : FramedSquareZeroExtension S Q}

/-- Relative maps over a fixed coefficient map are determined by their algebra maps. -/
@[ext]
theorem ext {f g : RelativeHom φ e₁ e₂} (h : f.hom = g.hom) : f = g := by
  cases f
  cases g
  cases h
  rfl

/-- The projection of an image is the original base value. -/
theorem map_proj (f : RelativeHom φ e₁ e₂) (x : ↥e₁.E) :
    e₂.proj.hom (f.hom x) = e₁.proj.hom x := by
  simpa using congrArg (fun h : e₁.E ⟶ S => h.hom x) f.comm

/-- The actual algebra map sends every source kernel element to the target kernel. -/
theorem ker_mem (f : RelativeHom φ e₁ e₂) (x : ↥e₁.E) (hx : x ∈ e₁.ker) :
    f.hom x ∈ e₂.ker := by
  rw [e₂.ker_eq, RingHom.mem_ker]
  change e₂.proj.hom (f.hom x) = 0
  rw [f.map_proj]
  exact RingHom.mem_ker.mp (e₁.ker_eq ▸ hx)

/-- The identity extension map lies over the identity coefficient map. -/
def id (e : FramedSquareZeroExtension S M) :
    RelativeHom (LinearMap.id : M.carrier →ₗ[↥S] M.carrier) e e where
  hom := 𝟙 e.E
  comm := Category.id_comp e.proj
  frame x hx := by
    change e.kerIso ⟨x.val, hx⟩ = e.kerIso x
    exact congrArg e.kerIso (Subtype.ext rfl)

/-- Compose the actual algebra maps and the specified coefficient maps in the same order. -/
def comp (f : RelativeHom φ e₁ e₂) (g : RelativeHom ψ e₂ e₃) :
    RelativeHom (ψ.comp φ) e₁ e₃ where
  hom := f.hom ≫ g.hom
  comm := by rw [Category.assoc, g.comm, f.comm]
  frame x hx := by
    have hy := f.ker_mem x.val x.property
    change e₃.kerIso ⟨g.hom (f.hom x.val), hx⟩ = ψ (φ (e₁.kerIso x))
    exact (g.frame ⟨f.hom x.val, hy⟩ hx).trans (congrArg ψ (f.frame x hy))

@[simp]
theorem id_hom (e : FramedSquareZeroExtension S M) : (id e).hom = 𝟙 e.E := rfl

@[simp]
theorem comp_hom (f : RelativeHom φ e₁ e₂) (g : RelativeHom ψ e₂ e₃) :
    (f.comp g).hom = f.hom ≫ g.hom := rfl

/-- Left identity retains the actual relative map and its coefficient map. -/
@[simp]
theorem id_comp (f : RelativeHom φ e₁ e₂) : (id e₁).comp f = f := by
  apply ext
  exact Category.id_comp f.hom

/-- Right identity retains the actual relative map and its coefficient map. -/
@[simp]
theorem comp_id (f : RelativeHom φ e₁ e₂) : f.comp (id e₂) = f := by
  apply ext
  exact Category.comp_id f.hom

/-- Relative composition is associative, including its coefficient index. -/
theorem comp_assoc (f : RelativeHom φ e₁ e₂) (g : RelativeHom ψ e₂ e₃)
    (h : RelativeHom χ e₃ e₄) : (f.comp g).comp h = f.comp (g.comp h) := by
  apply ext
  exact Category.assoc f.hom g.hom h.hom

/-- The actual induced map on kernels is linear for the stored canonical base actions. -/
def kernelMap (f : RelativeHom φ e₁ e₂) :
    letI := e₁.kerMod
    letI := e₂.kerMod
    ↥e₁.ker →ₗ[↥S] ↥e₂.ker := by
  letI := e₁.kerMod
  letI := e₂.kerMod
  exact
    { toFun := fun x => ⟨f.hom x.val, f.ker_mem x.val x.property⟩
      map_add' := by
        intro x y
        apply Subtype.ext
        exact f.hom.hom.map_add x.val y.val
      map_smul' := by
        intro s x
        apply e₂.kerIso.injective
        change e₂.kerIso
            ⟨f.hom ((s • x : ↥e₁.ker) : ↥e₁.E), _⟩ =
          e₂.kerIso (s • (⟨f.hom x.val, _⟩ : ↥e₂.ker))
        simp only [f.frame, LinearEquiv.map_smul, LinearMap.map_smul, RingHom.id_apply] }

/-- The kernel map has the original algebra map as its literal underlying value. -/
@[simp]
theorem kernelMap_val (f : RelativeHom φ e₁ e₂) (x : ↥e₁.ker) :
    (f.kernelMap x : ↥e₂.E) = f.hom x.val := rfl

/-- The induced kernel map realizes the specified coefficient framing square. -/
@[simp]
theorem kernelMap_frame (f : RelativeHom φ e₁ e₂) (x : ↥e₁.ker) :
    e₂.kerIso (f.kernelMap x) = φ (e₁.kerIso x) :=
  f.frame x (f.ker_mem x.val x.property)

/-- In the fixed framings, the actual kernel map is the given coefficient map. -/
theorem kernelMap_eq (f : RelativeHom φ e₁ e₂) (x : ↥e₁.ker) :
    f.kernelMap x = e₂.kerIso.symm (φ (e₁.kerIso x)) := by
  apply e₂.kerIso.injective
  rw [kernelMap_frame, LinearEquiv.apply_symm_apply]

/-- An actual algebra map sends framed kernel coordinates through the coefficient map. -/
theorem map_kerIso_symm (f : RelativeHom φ e₁ e₂) (m : M.carrier) :
    f.hom (e₁.kerIso.symm m).val = (e₂.kerIso.symm (φ m)).val := by
  simpa only [kernelMap_val, LinearEquiv.apply_symm_apply] using
    congrArg Subtype.val (kernelMap_eq f (e₁.kerIso.symm m))

/-- The kernel framing square also commutes as an equality of linear maps. -/
theorem kernelMap_frame_square (f : RelativeHom φ e₁ e₂) :
    letI := e₁.kerMod
    letI := e₂.kerMod
    e₂.kerIso.toLinearMap.comp f.kernelMap = φ.comp e₁.kerIso.toLinearMap := by
  letI := e₁.kerMod
  letI := e₂.kerMod
  ext x
  exact kernelMap_frame f x

/-- The induced kernel map of the relative identity is the native linear identity. -/
@[simp]
theorem kernelMap_id (e : FramedSquareZeroExtension S M) :
    letI := e.kerMod
    (id e).kernelMap = (LinearMap.id : ↥e.ker →ₗ[↥S] ↥e.ker) := by
  letI := e.kerMod
  ext x
  apply Subtype.ext
  rfl

/-- Induced kernel maps compose as the actual algebra maps do. -/
theorem kernelMap_comp (f : RelativeHom φ e₁ e₂) (g : RelativeHom ψ e₂ e₃) :
    letI := e₁.kerMod
    letI := e₂.kerMod
    letI := e₃.kerMod
    (f.comp g).kernelMap = g.kernelMap.comp f.kernelMap := by
  letI := e₁.kerMod
  letI := e₂.kerMod
  letI := e₃.kerMod
  ext x
  apply Subtype.ext
  rfl

section IdentityCoefficient

variable {a b c : FramedSquareZeroExtension S M}

/-- An existing framed map gives a relative map over the identity coefficient map. -/
def ofHom (f : Hom a b) :
    RelativeHom (LinearMap.id : M.carrier →ₗ[↥S] M.carrier) a b where
  hom := f.hom
  comm := f.comm
  frame := f.frame

/-- Relative maps over the identity coefficient map recover the existing framed maps. -/
def toHom (f : RelativeHom (LinearMap.id : M.carrier →ₗ[↥S] M.carrier) a b) :
    Hom a b where
  hom := f.hom
  comm := f.comm
  frame := f.frame

@[simp]
theorem ofHom_hom (f : Hom a b) : (ofHom f).hom = f.hom := rfl

@[simp]
theorem toHom_hom (f : RelativeHom (LinearMap.id : M.carrier →ₗ[↥S] M.carrier) a b) :
    f.toHom.hom = f.hom := rfl

@[simp]
theorem toHom_ofHom (f : Hom a b) : (ofHom f).toHom = f := by
  cases f
  rfl

@[simp]
theorem ofHom_toHom
    (f : RelativeHom (LinearMap.id : M.carrier →ₗ[↥S] M.carrier) a b) :
    ofHom f.toHom = f := by
  cases f
  rfl

/-- The identity-coefficient bridge is a genuine equivalence with the existing map type. -/
def equivHom (a b : FramedSquareZeroExtension S M) :
    RelativeHom (LinearMap.id : M.carrier →ₗ[↥S] M.carrier) a b ≃ Hom a b where
  toFun := toHom
  invFun := ofHom
  left_inv := ofHom_toHom
  right_inv := toHom_ofHom

/-- The identity-coefficient bridge retains the native framed identity. -/
@[simp]
theorem toHom_id (a : FramedSquareZeroExtension S M) : (id a).toHom = Hom.id a := by
  apply Hom.ext
  rfl

/-- The reverse identity-coefficient bridge retains the native framed identity. -/
@[simp]
theorem ofHom_id (a : FramedSquareZeroExtension S M) : ofHom (Hom.id a) = id a := by
  apply ext
  rfl

/-- The identity-coefficient bridge retains the native framed composition. -/
theorem toHom_comp
    (f : RelativeHom (LinearMap.id : M.carrier →ₗ[↥S] M.carrier) a b)
    (g : RelativeHom (LinearMap.id : M.carrier →ₗ[↥S] M.carrier) b c) :
    (f.comp g).toHom = f.toHom.comp g.toHom := by
  apply Hom.ext
  rfl

/-- The reverse identity-coefficient bridge retains the native framed composition. -/
theorem ofHom_comp (f : Hom a b) (g : Hom b c) :
    ofHom (f.comp g) = (ofHom f).comp (ofHom g) := by
  apply ext
  rfl

end IdentityCoefficient

end RelativeHom
end CommAlgCat.FramedSquareZeroExtension
