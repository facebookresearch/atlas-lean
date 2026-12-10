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

public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.Equiv

/-!
# Changing the coefficient framing of a square-zero extension

An S-linear equivalence `M ≃ N` changes the kernel framing by composition. The extending
algebra, projection, square-zero ideal and canonical lift action stay the same. The operation
respects projection- and framing-preserving extension equivalence, and the inverse coefficient
equivalence reverses it.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory

universe v u

namespace CommAlgCat
namespace FramedSquareZeroExtension

variable {k : Type v} [CommRing k] {S : CommAlgCat.{u} k}
variable {M N L : ModuleCat.{u} ↥S}

/-- Change the coefficient module through an actual linear equivalence of framings. -/
def reframe (e : FramedSquareZeroExtension S M) (α : M.carrier ≃ₗ[↥S] N.carrier) :
    FramedSquareZeroExtension S N := by
  letI := e.kerMod
  exact
    { E := e.E
      proj := e.proj
      ker := e.ker
      proj_surj := e.proj_surj
      ker_eq := e.ker_eq
      sqZero := e.sqZero
      kerMod := e.kerMod
      smul_eq_lift_mul := e.smul_eq_lift_mul
      kerIso := e.kerIso.trans α }

@[simp]
theorem reframe_E (e : FramedSquareZeroExtension S M) (α : M.carrier ≃ₗ[↥S] N.carrier) :
    (e.reframe α).E = e.E := rfl

@[simp]
theorem reframe_proj (e : FramedSquareZeroExtension S M)
    (α : M.carrier ≃ₗ[↥S] N.carrier) : (e.reframe α).proj = e.proj := rfl

@[simp]
theorem reframe_ker (e : FramedSquareZeroExtension S M)
    (α : M.carrier ≃ₗ[↥S] N.carrier) : (e.reframe α).ker = e.ker := rfl

@[simp]
theorem reframe_kerMod (e : FramedSquareZeroExtension S M)
    (α : M.carrier ≃ₗ[↥S] N.carrier) : (e.reframe α).kerMod = e.kerMod := rfl

/-- Reframing composes the coefficient value on every actual kernel element. -/
@[simp]
theorem reframe_kerIso (e : FramedSquareZeroExtension S M)
    (α : M.carrier ≃ₗ[↥S] N.carrier) (x : ↥e.ker) :
    (e.reframe α).kerIso x = α (e.kerIso x) := rfl

@[simp]
theorem reframe_refl (e : FramedSquareZeroExtension S M) :
    e.reframe (N := M) (LinearEquiv.refl ↥S M.carrier) = e := by
  cases e
  simp only [reframe, LinearEquiv.trans_refl]

/-- Coefficient changes compose as the linear equivalences do. -/
theorem reframe_trans (e : FramedSquareZeroExtension S M)
    (α : M.carrier ≃ₗ[↥S] N.carrier) (β : N.carrier ≃ₗ[↥S] L.carrier) :
    (e.reframe α).reframe β = e.reframe (α.trans β) := rfl

@[simp]
theorem reframe_symm (e : FramedSquareZeroExtension S M)
    (α : M.carrier ≃ₗ[↥S] N.carrier) : (e.reframe α).reframe (N := M) α.symm = e := by
  rw [reframe_trans, LinearEquiv.self_trans_symm, reframe_refl]

/-- An equivalence of framed extensions is retained by a coefficient framing change. -/
theorem Equiv.reframe (α : M.carrier ≃ₗ[↥S] N.carrier)
    {e₁ e₂ : FramedSquareZeroExtension S M} (h : Equiv e₁ e₂) :
    Equiv (e₁.reframe α) (e₂.reframe α) := by
  obtain ⟨φ, hφ, hker⟩ := h
  refine ⟨φ, hφ, ?_⟩
  intro x hx
  change α (e₂.kerIso ⟨φ.hom x.val, hx⟩) = α (e₁.kerIso x)
  exact congrArg α (hker x hx)

/-- Invertibility of the coefficient framing change also reflects extension equivalence. -/
theorem reframe_equiv_iff (α : M.carrier ≃ₗ[↥S] N.carrier)
    (e₁ e₂ : FramedSquareZeroExtension S M) :
    Equiv (e₁.reframe α) (e₂.reframe α) ↔ Equiv e₁ e₂ := by
  constructor
  · intro h
    obtain ⟨φ, hφ, hker⟩ := h
    refine ⟨φ, hφ, ?_⟩
    intro x hx
    apply α.injective
    exact hker x hx
  · exact Equiv.reframe α

/-- The native scalar negations commute with an S-linear coefficient equivalence. -/
theorem reframe_neg_comm (e : FramedSquareZeroExtension S M)
    (α : M.carrier ≃ₗ[↥S] N.carrier) :
    (e.reframe (N := M) (LinearEquiv.neg ↥S)).reframe α =
      (e.reframe α).reframe (N := N) (LinearEquiv.neg ↥S) := by
  rw [reframe_trans, reframe_trans]
  have h : (LinearEquiv.neg ↥S : M.carrier ≃ₗ[↥S] M.carrier).trans α =
      α.trans (LinearEquiv.neg ↥S : N.carrier ≃ₗ[↥S] N.carrier) := by
    ext x
    exact α.map_neg x
  exact congrArg (fun β : M.carrier ≃ₗ[↥S] N.carrier => e.reframe β) h

end FramedSquareZeroExtension
end CommAlgCat
