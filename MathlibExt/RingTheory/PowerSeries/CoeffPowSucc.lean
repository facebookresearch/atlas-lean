/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Coefficients of powers of a power series without constant term

If `f` has zero constant term, then `f ^ k` has no coefficients below degree `k`, so the
convolution formula for `coeff n (f * f ^ k)` collapses to the terms with `1 ≤ i ≤ n - k`:
`coeff n (f ^ (k + 1)) = ∑ i ∈ Icc 1 (n - k), coeff i f * coeff (n - i) (f ^ k)` for `k + 1 ≤ n`.
This is the recurrence for the composita `[xⁿ] f ^ k` of `f`.

## Main results

* `PowerSeries.coeff_pow_succ_eq_sum_Icc`: the recurrence.
-/

@[expose] public section

namespace PowerSeries

/-- For a power series `f` with zero constant term and `k + 1 ≤ n`,
`coeff n (f ^ (k + 1)) = ∑ i ∈ Finset.Icc 1 (n - k), coeff i f * coeff (n - i) (f ^ k)`. -/
theorem coeff_pow_succ_eq_sum_Icc {R : Type*} [CommRing R] (f : PowerSeries R)
    (hf : constantCoeff f = 0) (k : ℕ) (n : ℕ) (hn : k + 1 ≤ n) :
    (coeff (R := R) n) (f ^ (k + 1)) =
    ∑ i ∈ Finset.Icc 1 (n - k), (coeff (R := R) i) f * (coeff (R := R) (n - i)) (f ^ k) := by
  have h0 : (coeff (R := R) 0) f = 0 := by
    have h := congr_fun coeff_zero_eq_constantCoeff f
    exact h.trans hf
  have hvan : ∀ j < k, (coeff (R := R) j) (f ^ k) = 0 := by
    intro j hj
    exact X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd (X_dvd_iff.mpr hf) k) j hj
  have heq : f ^ (k + 1) = f * f ^ k := by ring
  rw [heq, coeff_mul]
  have hconv := Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b => (coeff (R := R) a) f * (coeff (R := R) b) (f ^ k)) n
  rw [hconv]
  symm
  apply Finset.sum_subset
  · intro x hx
    simp only [Finset.mem_Icc] at hx
    simp only [Finset.mem_range]
    omega
  · intro x hx hxnot
    simp only [Finset.mem_range] at hx
    simp only [Finset.mem_Icc] at hxnot
    by_cases hx0 : x = 0
    · subst hx0; simp [h0]
    · have hxge1 : 1 ≤ x := by omega
      have hxgt : n - k < x := by
        by_contra h
        exact hxnot ⟨hxge1, not_lt.mp h⟩
      have hlt : n - x < k := by omega
      rw [hvan _ hlt, mul_zero]

end PowerSeries
