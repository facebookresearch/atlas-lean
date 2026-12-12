/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.RingsOfMPolynomials

import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Tests for rings of M-polynomials

The endomorphism monoid of a polynomial ring acts on coefficients by substitution. Translation
and squaring test the coefficient action, left shifts and composition order. Evaluation at two
distinct generator values tests the equivariant extension and its uniqueness.

Source: Gleb Pogudin, Thomas Scanlon and Michael Wibmer, *Solving difference equations in
sequences: universality and undecidability*, Forum of Mathematics, Sigma 8 (2020), e33,
https://doi.org/10.1017/fms.2020.14; read in arXiv:1909.03239v2, Definitions 2.3 and 2.10
and Example 2.5 of Section 2.
-/

@[expose] public section

namespace MathlibExtTest.Algebra.RingsOfMPolynomials

open MvPolynomial MathlibExt.Algebra.RingsOfMPolynomialsWanted

private abbrev R := MvPolynomial Unit ℤ

private abbrev E := R →+* R

private abbrev P := MvPolynomial (E × Fin 2) R

private noncomputable def shift : E := eval₂Hom C (fun _ ↦ X () + 1)

private noncomputable def square : E := eval₂Hom C (fun _ ↦ X () ^ 2)

private noncomputable def values (i : Fin 2) : R := X () + C (i.val : ℤ)

example : ∃ σ : E →* (P →+* P),
    σ shift (C (X ())) = C (X () + 1) ∧
    σ shift (X (square, 1)) = X (shift * square, 1) ∧
    σ (shift * square) (C (X ())) = C ((X () + 1) ^ 2) ∧
    σ (square * shift) (C (X ())) = C (X () ^ 2 + 1) := by
  obtain ⟨σ, hC, hX, _⟩ := ringsOfMPolynomials_free.{0, 0, 0} E R 2
  refine ⟨σ, ?_, hX shift square 1, ?_, ?_⟩
  · simpa [shift] using hC shift (X ())
  · rw [σ.map_mul]
    change σ shift (σ square (C (X ()))) = _
    rw [hC, hC]
    simp [shift, square]
  · rw [σ.map_mul]
    change σ square (σ shift (C (X ()))) = _
    rw [hC, hC]
    simp [shift, square]

example : ∃ (σ : E →* (P →+* P)) (F : P →+* R),
    (∀ a : R, F (C a) = a) ∧
    (∀ i : Fin 2, F (X (1, i)) = values i) ∧
    F (C (X ()) * X (shift, 0) + X (square, 1)) =
      X () * (X () + 1) + (X () ^ 2 + 1) ∧
    (∀ (m : E) (p : P), F (σ m p) = m • F p) ∧
    ∀ G : P →+* R,
      (∀ a : R, G (C a) = a) ∧
      (∀ i : Fin 2, G (X (1, i)) = values i) ∧
      (∀ (m : E) (p : P), G (σ m p) = m • G p) → G = F := by
  obtain ⟨σ, _, hX, hfree⟩ := ringsOfMPolynomials_free.{0, 0, 0} E R 2
  obtain ⟨F, ⟨hFC, hFX, hFσ⟩, hUnique⟩ :=
    hfree R (RingHom.id R) (fun _ _ ↦ rfl) values
  have hshift (m : E) (i : Fin 2) : F (X (m, i)) = m (values i) := by
    simpa only [hX, mul_one, hFX, RingHom.smul_def] using hFσ m (X (1, i))
  refine ⟨σ, F, hFC, hFX, ?_, hFσ, hUnique⟩
  simp [hFC, hshift, values, shift, square]

end MathlibExtTest.Algebra.RingsOfMPolynomials
