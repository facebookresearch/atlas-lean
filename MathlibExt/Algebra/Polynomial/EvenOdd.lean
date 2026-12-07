/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Expand

/-!
# Even and odd coefficient polynomials

The compressed even and odd parts of `f` are `f.contract 2` and
`f.divX.contract 2`. Their coefficients are those of `f` at indices
`2 * k` and `2 * k + 1`, respectively.

Adapted from the repository's formalization of Amotz Oppenheim and Mark Shusterman,
*Squarefree polynomials with prescribed coefficients* (2017), arXiv:1707.06528v1.
-/

public section

namespace Polynomial

/-- The natural degree of the compressed even part is at most half the degree bound. -/
theorem natDegree_contract_two_le {R : Type*} [CommRing R] {f : R[X]} {d : ℕ}
    (hf : f.natDegree ≤ d) : (f.contract 2).natDegree ≤ d / 2 := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [coeff_contract two_ne_zero]
  exact coeff_eq_zero_of_natDegree_lt (by omega)

/-- The compressed odd part has degree bounded by half the degree bound after subtracting one. -/
theorem natDegree_divX_contract_two_le {R : Type*} [CommRing R] {f : R[X]} {d : ℕ}
    (hf : f.natDegree ≤ d) : (f.divX.contract 2).natDegree ≤ (d - 1) / 2 :=
  natDegree_contract_two_le (natDegree_divX_eq_natDegree_tsub_one.trans_le (Nat.sub_le_sub_right hf 1))

/-- The compressed odd part commutes with coefficient maps. -/
theorem map_divX_contract_two {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (f : R[X]) : (f.divX.contract 2).map φ = (f.map φ).divX.contract 2 := by
  ext k
  simp only [coeff_map, coeff_contract two_ne_zero, coeff_divX]

/-- The compressed even part of `X * f` is `X` times the compressed odd part of `f`. -/
theorem contract_two_X_mul {R : Type*} [CommRing R] (f : R[X]) :
    (X * f).contract 2 = X * f.divX.contract 2 := by
  ext k
  cases k with
  | zero => simp [coeff_contract two_ne_zero]
  | succ k =>
    rw [coeff_contract two_ne_zero, coeff_X_mul, coeff_contract two_ne_zero, coeff_divX,
      show (k + 1) * 2 = (k * 2 + 1) + 1 by omega, coeff_X_mul]

/-- Reconstruct a polynomial from its compressed even and odd coefficient polynomials. -/
theorem expand_contract_two_add_X_mul_expand_divX_contract_two {R : Type*} [CommRing R]
    (f : R[X]) : expand R 2 (f.contract 2) + X * expand R 2 (f.divX.contract 2) = f := by
  ext k
  rw [coeff_add]
  cases k with
  | zero =>
    simp [coeff_expand (by decide : 0 < 2), coeff_contract two_ne_zero]
  | succ k =>
    rw [coeff_X_mul, coeff_expand (by decide : 0 < 2), coeff_expand (by decide : 0 < 2),
      coeff_contract two_ne_zero, coeff_contract two_ne_zero, coeff_divX]
    by_cases hk : 2 ∣ k
    · have hn : ¬ 2 ∣ k + 1 := by omega
      rw [ite_eq_right hn, ite_eq_left hk, zero_add, Nat.div_mul_cancel hk]
    · have hn : 2 ∣ k + 1 := by omega
      rw [ite_eq_left hn, ite_eq_right hk, add_zero, Nat.div_mul_cancel hn]

end Polynomial
