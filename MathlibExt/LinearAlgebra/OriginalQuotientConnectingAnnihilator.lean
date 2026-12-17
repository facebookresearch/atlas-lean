/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.OriginalFilteredConnectingSquares

/-!
# Integer coefficient annihilators of actual quotient connecting maps

The original connecting map is a supplied linear map on actual modules. Its
native quotient map is evaluated on original representatives. If an integer
kills every original target class, it kills the actual quotient connecting map;
if that map is surjective, the converse holds. These are native quotient and
coefficient statements, with no expected connecting or graded isomorphism.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace Submodule

universe u v

variable {A : Type u} [AddCommGroup A] [Module ℤ A]
    {B : Type v} [AddCommGroup B] [Module ℤ B]
    (δ : A →ₗ[ℤ] B) (Q : Submodule ℤ A) (V : Submodule ℤ B)
    (hQ : Q ≤ V.comap δ)

/-- **Original quotient connecting map has its original scalar value.**

For \(a\in\mathbb Z\), the actual native quotient map sends
\([ax]\) to \([aδ(x)]\).

Source: derived here.
-/
theorem originalConnectingQuotientMap_zsmul (a : ℤ) (x : A) :
    originalConnectingQuotientMap δ Q V hQ (a • Submodule.Quotient.mk x) =
      a • Submodule.Quotient.mk (δ x) :=
  (originalConnectingQuotientMap δ Q V hQ).map_smul a (Submodule.Quotient.mk x)

/-- **Target coefficient annihilation kills the actual quotient connecting map.**

If \(a\) annihilates every actual class in \(B/V\), then
\(a\,δ_Q=0\) as the original quotient-map linear map value.

Source: derived here.
-/
theorem originalConnectingQuotientMap_zsmul_zero_of_target
    (a : ℤ) (ha : ∀ y : B ⧸ V, a • y = 0) :
    a • originalConnectingQuotientMap δ Q V hQ = 0 := by
  ext x
  exact ha (originalConnectingQuotientMap δ Q V hQ x)

/-- **A surjective original quotient connecting map detects target annihilation.**

If the actual \(δ_Q:A/Q\to B/V\) is surjective, then
\(aδ_Q=0\iff\forall y\in B/V, ay=0\).

Source: derived here.
-/
theorem originalConnectingQuotientMap_zsmul_zero_iff_target
    (a : ℤ) (hδ : Function.Surjective (originalConnectingQuotientMap δ Q V hQ)) :
    a • originalConnectingQuotientMap δ Q V hQ = 0 ↔ ∀ y : B ⧸ V, a • y = 0 := by
  constructor
  · intro h y
    obtain ⟨x, rfl⟩ := hδ y
    have hx := congrArg (fun f => f x) h
    exact hx
  · exact originalConnectingQuotientMap_zsmul_zero_of_target δ Q V hQ a

/-- **Original source coefficient annihilation kills connecting values.**

For each actual source class \(x\), \(ax=0\) implies \(aδ_Q(x)=0\)
by the original linearity equation.

Source: derived here.
-/
theorem originalConnectingQuotientMap_annihilator_of_source
    (a : ℤ) (x : A ⧸ Q) (hx : a • x = 0) :
    a • originalConnectingQuotientMap δ Q V hQ x = 0 := by
  rw [← (originalConnectingQuotientMap δ Q V hQ).map_smul, hx, map_zero]

/-- **Original coefficient maps preserve connecting annihilators.**

For the actual square \(gδ=δ'f\), if \(aδ_Q(x)=0\), then
\(aδ'_{Q'}(f_Qx)=0\), using the actual native quotient square.

Source: derived here.
-/
theorem originalConnectingQuotientSquare_annihilator
    {A' : Type*} [AddCommGroup A'] [Module ℤ A']
    {B' : Type*} [AddCommGroup B'] [Module ℤ B']
    (δ' : A' →ₗ[ℤ] B') (f : A →ₗ[ℤ] A') (g : B →ₗ[ℤ] B')
    (Q' : Submodule ℤ A') (V' : Submodule ℤ B')
    (hδQ' : Q' ≤ V'.comap δ') (hfQ : Q ≤ Q'.comap f) (hgV : V ≤ V'.comap g)
    (hcomm : ∀ x : A, g (δ x) = δ' (f x))
    (a : ℤ) (x : A ⧸ Q) (hx : a • originalConnectingQuotientMap δ Q V hQ x = 0) :
    a • originalConnectingQuotientMap δ' Q' V' hδQ' ((Q.mapQ Q' f hfQ) x) = 0 := by
  have h := congrArg (fun k => k x)
    (originalConnectingQuotientSquare δ δ' f g Q V Q' V' hQ hδQ' hfQ hgV hcomm)
  change (V.mapQ V' g hgV) (originalConnectingQuotientMap δ Q V hQ x) =
    originalConnectingQuotientMap δ' Q' V' hδQ' ((Q.mapQ Q' f hfQ) x) at h
  rw [← h, ← (V.mapQ V' g hgV).map_smul, hx, map_zero]

end Submodule
