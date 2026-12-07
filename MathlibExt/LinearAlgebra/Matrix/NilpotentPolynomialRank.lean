/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Rank of a polynomial in a nilpotent matrix

If `B` is a nilpotent square matrix over a field and `p` is a polynomial whose lowest nonzero
coefficient is in degree `k`, then `p(B)` has the same rank as `B ^ k`: `p(B) = B ^ k · u(B)` with
`u(B)` invertible.

## Main declarations

* `Matrix.rank_aeval_eq_rank_pow_of_isNilpotent`
-/

@[expose] public section

open Matrix Polynomial

namespace Matrix

/-- Over a field `F`, for a nilpotent matrix `B` and a polynomial `p` whose coefficients vanish
below degree `k` and with `p.coeff k ≠ 0`, `rank (p(B)) = rank (B ^ k)`. -/
theorem rank_aeval_eq_rank_pow_of_isNilpotent {m : ℕ} [DecidableEq (Fin m)] {F : Type*} [Field F]
    (B : Matrix (Fin m) (Fin m) F) (hB : IsNilpotent B)
    (p : F[X]) (k : ℕ) (hk : p.coeff k ≠ 0)
    (hlow : ∀ i, i < k → p.coeff i = 0) :
    (aeval B p).rank = (B ^ k).rank := by
  have hdvd : X ^ k ∣ p := X_pow_dvd_iff.mpr hlow
  obtain ⟨q, hpq⟩ := hdvd
  have heval : aeval B p = B ^ k * aeval B q := by
    rw [hpq, map_mul, map_pow, aeval_X]
  rw [heval]
  have hq0 : q.coeff 0 ≠ 0 := by
    have h : (X ^ k * q).coeff (0 + k) = q.coeff 0 := coeff_X_pow_mul q k 0
    simp only [zero_add] at h
    rw [← hpq] at h
    exact h ▸ hk
  have hunit : IsUnit (aeval B q) := by
    have hnil : IsNilpotent (aeval B q - algebraMap F _ (q.coeff 0)) := by
      have heq2 : aeval B q - algebraMap F _ (q.coeff 0) = aeval B (q - C (q.coeff 0)) := by
        simp [map_sub, aeval_C]
      rw [heq2]
      have hXdvd : X ∣ (q - C (q.coeff 0)) := by
        rw [X_dvd_iff, coeff_sub, coeff_C_zero, sub_self]
      obtain ⟨r, hr⟩ := hXdvd
      rw [hr, map_mul, aeval_X]
      have hcomm : Commute B (aeval B r) := by
        have h1 : B * aeval B r = aeval B (X * r) := by
          rw [map_mul, aeval_X]
        have h2 : aeval B r * B = aeval B (r * X) := by
          rw [map_mul, aeval_X]
        rw [Commute, SemiconjBy, h1, h2, mul_comm X r]
      exact hcomm.isNilpotent_mul_right hB
    have hu : IsUnit (algebraMap F (Matrix (Fin m) (Fin m) F) (q.coeff 0)) :=
      IsUnit.map (algebraMap F _) (Ne.isUnit hq0)
    have hcomm : Commute (aeval B q - algebraMap F _ (q.coeff 0)) (algebraMap F _ (q.coeff 0)) :=
      (Algebra.commute_algebraMap_right _ _)
    have h := hnil.isUnit_add_right_of_commute hu hcomm
    rwa [sub_add_cancel] at h
  exact rank_mul_eq_left_of_isUnit_det (aeval B q) (B ^ k)
      ((isUnit_iff_isUnit_det _).mp hunit)

end Matrix
