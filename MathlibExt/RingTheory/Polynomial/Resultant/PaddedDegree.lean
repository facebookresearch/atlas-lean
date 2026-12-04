/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-!
# Polynomial resultants with degree bounds

The product formulas allow upper bounds on the factor degrees, including strict bounds.
Over a field, a nonzero resultant at valid bounds with positive total size gives coprimality.

Adapted from the repository's formalization of Amotz Oppenheim and Mark Shusterman,
*Squarefree polynomials with prescribed coefficients* (2017), arXiv:1707.06528v1.
-/

public section

namespace Polynomial

/-- Multiplicativity in the right argument of a resultant at the sum of the factor degree bounds. -/
theorem resultant_mul_right_of_natDegree_le {R : Type*} [CommRing R]
    (f g h : R[X]) (m a b : ℕ) (hf : f.natDegree ≤ m)
    (hg : g.natDegree ≤ a) (hh : h.natDegree ≤ b) :
    resultant f (g * h) m (a + b) = resultant f g m a * resultant f h m b := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hg
  obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le hh
  rw [show g.natDegree + u + (h.natDegree + v) =
      (g.natDegree + h.natDegree) + (u + v) by omega,
    resultant_add_right_deg _ _ _ _ _ natDegree_mul_le,
    resultant_mul_right _ _ _ _ hf,
    resultant_add_right_deg _ _ _ _ _ le_rfl,
    resultant_add_right_deg _ _ _ _ _ le_rfl, pow_add]
  ring

/-- Multiplicativity in the left argument of a resultant at the sum of the factor degree bounds. -/
theorem resultant_mul_left_of_natDegree_le {R : Type*} [CommRing R]
    (f g h : R[X]) (a b n : ℕ) (hf : f.natDegree ≤ a)
    (hg : g.natDegree ≤ b) (hh : h.natDegree ≤ n) :
    resultant (f * g) h (a + b) n = resultant f h a n * resultant g h b n := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hf
  obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le hg
  rw [show f.natDegree + u + (g.natDegree + v) =
      (f.natDegree + g.natDegree) + (u + v) by omega,
    resultant_add_left_deg _ _ _ _ _ natDegree_mul_le,
    resultant_mul_left _ _ _ _ hh,
    resultant_add_left_deg _ _ _ _ _ le_rfl,
    resultant_add_left_deg _ _ _ _ _ le_rfl, mul_add, pow_add, pow_add]
  ring

/-- A nonzero resultant over a field gives coprimality when the degree bounds are valid and
at least one bound is positive. -/
theorem isCoprime_of_resultant_ne_zero {F : Type*} [Field F]
    (f g : F[X]) (m n : ℕ) (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n)
    (hmn : m ≠ 0 ∨ n ≠ 0) (hr : resultant f g m n ≠ 0) : IsCoprime f g := by
  obtain ⟨p, q, -, -, he⟩ := exists_mul_add_mul_eq_C_resultant f g hf hg hmn
  refine ⟨C (resultant f g m n)⁻¹ * p, C (resultant f g m n)⁻¹ * q, ?_⟩
  calc
    _ = C (resultant f g m n)⁻¹ * (f * p + g * q) := by ring
    _ = 1 := by rw [he, ← C.map_mul, inv_mul_cancel₀ hr, C_1]

end Polynomial
