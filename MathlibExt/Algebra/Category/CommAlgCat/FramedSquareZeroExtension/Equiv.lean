/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
Author: @toskua, Avocado
-/
module

public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.Basic

/-!
# Isomorphism classes of framed square-zero extensions

Two framed extensions are equivalent when an actual algebra isomorphism preserves the
projection to S and induces the identity on the fixed kernel coefficient M. The latter
condition retains the framing, rather than only the unframed kernel ideal. The relation
is reflexive, symmetric and transitive, and its quotient is the extension-class type.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory

universe v u

namespace CommAlgCat

variable {k : Type v} [CommRing k]

/-- An actual algebra isomorphism over S preserving the fixed kernel framing in M. -/
def FramedSquareZeroExtension.Equiv {S : CommAlgCat.{u} k} {M : ModuleCat.{u} ↥S}
    (e₁ e₂ : FramedSquareZeroExtension S M) : Prop :=
  ∃ φ : e₁.E ≅ e₂.E, φ.hom ≫ e₂.proj = e₁.proj ∧
    ∀ x : ↥e₁.ker, ∀ h : φ.hom x.val ∈ e₂.ker,
      e₂.kerIso ⟨φ.hom x.val, h⟩ = e₁.kerIso x

/-- A projection-preserving algebra isomorphism sends the actual source kernel
into the actual target kernel. -/
lemma FramedSquareZeroExtension.ker_map {S : CommAlgCat.{u} k}
    {M : ModuleCat.{u} ↥S} {e₁ e₂ : FramedSquareZeroExtension S M} {φ : e₁.E ≅ e₂.E}
    (hφ : φ.hom ≫ e₂.proj = e₁.proj) (x : ↥e₁.E) (hx : x ∈ e₁.ker) :
    φ.hom x ∈ e₂.ker := by
  rw [e₁.ker_eq] at hx
  have hx0 : e₁.proj.hom.toRingHom x = 0 := RingHom.mem_ker.mp hx
  have happ : e₂.proj.hom.toRingHom (φ.hom x) =
      e₁.proj.hom.toRingHom x := by
    have hcc := congr_arg (fun f : e₁.E ⟶ S => f.hom.toRingHom x) hφ
    simpa using hcc
  rw [e₂.ker_eq, RingHom.mem_ker, happ, hx0]

/-- Projection- and framing-preserving isomorphism is a setoid relation. -/
instance FramedSquareZeroExtension.setoid (S : CommAlgCat.{u} k) (M : ModuleCat.{u} ↥S) :
    Setoid (FramedSquareZeroExtension S M) where
  r := FramedSquareZeroExtension.Equiv
  iseqv :=
    { refl := fun e =>
        ⟨Iso.refl e.E, by simp, fun x h => by
          have hx : (⟨(Iso.refl e.E).hom x.val, h⟩ : ↥e.ker) = x :=
            Subtype.ext rfl
          rw [hx]⟩
      symm := by
        intro e₁ e₂ h
        obtain ⟨φ, hφ, hker⟩ := h
        refine ⟨φ.symm, ?_, ?_⟩
        · rw [Iso.symm_hom, ← hφ, ← Category.assoc, Iso.inv_hom_id,
            Category.id_comp]
        · intro y h
          have hxy : φ.hom (φ.inv y.val) = y.val :=
            Iso.inv_hom_id_apply φ y.val
          have h' : φ.hom (φ.inv y.val) ∈ e₂.ker := by
            rw [hxy]
            exact y.property
          have hcc := hker ⟨φ.inv y.val, h⟩ h'
          rw [show (⟨φ.hom (φ.inv y.val), h'⟩ : ↥e₂.ker) = y from
            Subtype.ext hxy] at hcc
          exact hcc.symm
      trans := by
        intro e₁ e₂ e₃ h₁₂ h₂₃
        obtain ⟨φ, hφ, hkerφ⟩ := h₁₂
        obtain ⟨ψ, hψ, hkerψ⟩ := h₂₃
        refine ⟨φ ≪≫ ψ, ?_, ?_⟩
        · rw [Iso.trans_hom, Category.assoc, hψ, hφ]
        · intro x h
          have hy : φ.hom x.val ∈ e₂.ker :=
            FramedSquareZeroExtension.ker_map hφ x.val x.property
          have h'' : ψ.hom (φ.hom x.val) ∈ e₃.ker := h
          have e2 := hkerφ x hy
          have e3 := hkerψ ⟨φ.hom x.val, hy⟩ h''
          rw [show (⟨(φ ≪≫ ψ).hom x.val, h⟩ : ↥e₃.ker) =
              ⟨ψ.hom (φ.hom x.val), h''⟩ from
            Subtype.ext (by simp [Iso.trans_hom])]
          exact e3.trans e2 }

/-- Equivalence classes of framed commutative square-zero extensions with fixed
base algebra S and fixed coefficient module M. -/
abbrev Exalcomm (S : CommAlgCat.{u} k) (M : ModuleCat.{u} ↥S) : Type (max v (u + 1)) :=
  Quotient (FramedSquareZeroExtension.setoid S M)

end CommAlgCat
