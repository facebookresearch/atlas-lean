/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.Kaehler.HochschildPresentation
import Mathlib.Algebra.Polynomial.Derivation

/-!
# The Hochschild presentation on integral polynomials

The actual presentation is exact for the algebra of integral polynomials.
Its cokernel class of 1 tensor X maps to dX. The native polynomial derivation
sending X to one detects this class, so it is nonzero.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
namespace PolynomialPresentationTests
open KaehlerDifferential.Hochschild
private abbrev A := Polynomial ℤ
private def x : (cokernel (presentation ℤ A).f : ModuleCat.{0} A) :=
  (cokernel.π (presentation ℤ A).f).hom ((1 : A) ⊗ₜ[ℤ] (Polynomial.X : A))
private lemma x_image :
    ((presentationCokernelIso ℤ A).hom).hom x = KaehlerDifferential.D ℤ A Polynomial.X := by
  have h := ConcreteCategory.congr_hom (presentationCokernelIso_π ℤ A)
    ((1 : A) ⊗ₜ[ℤ] (Polynomial.X : A))
  change ((presentationCokernelIso ℤ A).hom).hom
    ((cokernel.π (presentation ℤ A).f).hom ((1 : A) ⊗ₜ[ℤ] (Polynomial.X : A))) =
      (KaehlerDifferential.D ℤ A).tensorProductTo ((1 : A) ⊗ₜ[ℤ] (Polynomial.X : A)) at h
  rw [Derivation.tensorProductTo_tmul, one_smul] at h
  exact h
private lemma x_ne_zero : x ≠ 0 := by
  intro h
  have hx : KaehlerDifferential.D ℤ A Polynomial.X = 0 := by
    rw [← x_image, h, map_zero]
  have bad := congrArg (Polynomial.mkDerivation ℤ (1 : A)).liftKaehlerDifferential hx
  rw [Derivation.liftKaehlerDifferential_comp_D, Polynomial.mkDerivation_X, map_zero] at bad
  exact one_ne_zero bad
example :
    (presentation ℤ A).Exact ∧
      ((presentationCokernelIso ℤ A).hom).hom x =
        KaehlerDifferential.D ℤ A Polynomial.X ∧ x ≠ 0 := by
  exact ⟨CategoryTheory.ShortComplex.exact_of_g_is_cokernel (presentation ℤ A)
    (presentationIsCokernel ℤ A), x_image, x_ne_zero⟩
end PolynomialPresentationTests
