/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Calculus.ContDiffTaylorAlgebra.Quotient
import Mathlib.Tactic.NormNum

/-! # Clients for the smooth Taylor quotient -/

open ContDiffTaylor MvPolynomial

noncomputable section

namespace ContDiffTaylorQuotientTest

local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "S₂" => smoothFunctions E₂

private abbrev mixed : MvPolynomial (Fin 2) ℝ := X 0 * X 1

private theorem mixed_class_ne_zero :
    (Ideal.Quotient.mk (idealOfVars (Fin 2) ℝ ^ 3) mixed : TaylorQuotient 2 2) ≠ 0 := by
  intro h
  have hm := Ideal.Quotient.eq_zero_iff_mem.mp h
  have heq : mixed = monomial (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1) 1 := by
    simp only [mixed, X, monomial_mul_monomial, one_mul]
  rw [heq, monomial_mem_pow_idealOfVars_iff _ _ one_ne_zero] at hm
  norm_num [Finsupp.degree_single] at hm

/-- The Taylor homomorphism preserves the true mixed term at order two, and that term survives. -/
example (x : E₂) : taylorAlgHom x 2 (increment x 0 * increment x 1) =
    Ideal.Quotient.mk _ mixed ∧ taylorAlgHom x 2 (increment x 0 * increment x 1) ≠ 0 := by
  have h : taylorAlgHom x 2 (increment x 0 * increment x 1) = Ideal.Quotient.mk _ mixed := by
    simp [map_mul]
  exact ⟨h, h.symm ▸ mixed_class_ne_zero⟩

/-- The inverse sends the literal mixed class back to the product of the two smooth increments. -/
example (x : E₂) : (smoothQuotientAlgEquiv x 2).symm (Ideal.Quotient.mk _ mixed) =
    Ideal.Quotient.mk (coordinateIdeal x ^ 3) (increment x 0 * increment x 1) := by
  rw [smoothQuotientAlgEquiv_symm_mk]
  simp

/-- The canonical order-one factor kills that same mixed product. -/
example (x : E₂) :
    (Ideal.Quotient.factorₐ ℝ (Ideal.pow_le_pow_right (I := idealOfVars (Fin 2) ℝ)
      (show 2 ≤ 3 by decide))) (taylorAlgHom x 2 (increment x 0 * increment x 1)) = 0 := by
  have h := AlgHom.congr_fun (factor_comp_taylorAlgHom x (show 1 ≤ 2 by decide))
    (increment x 0 * increment x 1)
  calc
    _ = taylorAlgHom x 1 (increment x 0 * increment x 1) := h
    _ = 0 := by
      rw [map_mul, taylorAlgHom_increment, taylorAlgHom_increment, ← map_mul]
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      rw [pow_two]
      exact Ideal.mul_mem_mul Ideal.mem_span_range_self Ideal.mem_span_range_self

/-- At arity zero the Taylor algebra map preserves the scalar, for every order. -/
example (k : ℕ) (c : ℝ) :
    taylorAlgHom (0 : EuclideanSpace ℝ (Fin 0)) k
      (algebraMap ℝ (smoothFunctions (EuclideanSpace ℝ (Fin 0))) c) =
      algebraMap ℝ (TaylorQuotient 0 k) c :=
  (taylorAlgHom (0 : EuclideanSpace ℝ (Fin 0)) k).commutes c

end ContDiffTaylorQuotientTest
