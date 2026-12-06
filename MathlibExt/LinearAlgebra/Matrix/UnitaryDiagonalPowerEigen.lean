/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.Star.Real

/-!
# Roots of det(diag(z ^ m) - U) for unitary U lie on the unit circle

Let `A` be an `n × n` unitary complex matrix and `m i` positive integers. If
`det (diag (z ^ m i) - A) = 0` for some `z ≠ 0`, then `|z| = 1`: a nonzero `v` with
`A v = diag (z ^ m i) v` has `‖A v‖ = ‖v‖`, which is impossible if all `|z| ^ m i` are `< 1` or all
are `> 1`.

## Main results

* `Matrix.norm_eq_one_of_det_diagonal_pow_sub_eq_zero`
-/

@[expose] public section

open Matrix Complex Finset

namespace Matrix

/-- If `Aᴴ A = 1`, all `m i > 0` and `det (diagonal (fun i => z ^ m i) - A) = 0` with `z ≠ 0`, then
`‖z‖ = 1`. -/
theorem norm_eq_one_of_det_diagonal_pow_sub_eq_zero {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.conjTranspose * A = 1)
    (m : Fin n → ℕ) (hm : ∀ i, 0 < m i)
    (z : ℂ) (_hz : z ≠ 0)
    (hdet : (diagonal (fun i => z ^ m i) - A).det = 0) :
    ‖z‖ = 1 := by
  set D := diagonal (fun i => z ^ m i)
  obtain ⟨v, hv_ne, hv_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hAv : A.mulVec v = D.mulVec v := by
    have h : D.mulVec v - A.mulVec v = 0 := by rw [← sub_mulVec]; exact hv_eq
    exact eq_of_sub_eq_zero h |>.symm
  have hunit : star (A *ᵥ v) ⬝ᵥ (A *ᵥ v) = star v ⬝ᵥ v := by
    rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul]
    simp [hA]
  have hDnorm : star (D *ᵥ v) ⬝ᵥ (D *ᵥ v) = star v ⬝ᵥ v := by
    rw [← hAv]; exact hunit
  have normSq_dot : ∀ w : Fin n → ℂ,
      star w ⬝ᵥ w = (↑(∑ i, normSq (w i)) : ℂ) := by
    intro w
    simp [dotProduct, Pi.star_apply, mul_comm (starRingEnd ℂ _) _, Complex.normSq_eq_conj_mul_self]
  have hreal : (∑ i : Fin n, normSq ((D *ᵥ v) i) : ℝ) = ∑ i, normSq (v i) := by
    have h1 := normSq_dot (D *ᵥ v)
    have h2 := normSq_dot v
    rw [h1, h2] at hDnorm
    exact_mod_cast hDnorm
  have hexpand : ∀ i, normSq ((D *ᵥ v) i) = normSq z ^ m i * normSq (v i) := by
    intro i
    simp [D, mulVec, diagonal, dotProduct, map_mul, map_pow]
  rw [show (∑ i : Fin n, normSq ((D *ᵥ v) i) : ℝ) = ∑ i, normSq z ^ m i * normSq (v i) from
    Finset.sum_congr rfl (fun i _ => hexpand i)] at hreal
  suffices h : normSq z = 1 by
    have := Complex.normSq_eq_norm_sq z
    nlinarith [norm_nonneg z]
  by_contra h_ne
  have hv_exists : ∃ i : Fin n, normSq (v i) ≠ 0 := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    apply hv_ne
    ext i
    exact normSq_eq_zero.mp (hall i)
  obtain ⟨i₀, hi₀⟩ := hv_exists
  have hpos : (0 : ℝ) < normSq (v i₀) := lt_of_le_of_ne (normSq_nonneg _) (Ne.symm hi₀)
  rcases lt_or_gt_of_ne h_ne with hlt | hgt
  · have hsum_lt : ∑ i : Fin n, normSq z ^ m i * normSq (v i) < ∑ i, normSq (v i) := by
      apply Finset.sum_lt_sum
      · intro i _
        apply mul_le_of_le_one_left (normSq_nonneg _)
        exact pow_le_one₀ (normSq_nonneg _) (le_of_lt hlt)
      · exact ⟨i₀, Finset.mem_univ _, by
          have hpow : normSq z ^ m i₀ < 1 :=
            pow_lt_one₀ (normSq_nonneg _) hlt (Nat.pos_iff_ne_zero.mp (hm i₀))
          nlinarith⟩
    linarith
  · have hsum_gt : ∑ i : Fin n, normSq (v i) < ∑ i, normSq z ^ m i * normSq (v i) := by
      apply Finset.sum_lt_sum
      · intro i _
        exact le_mul_of_one_le_left (normSq_nonneg _) (one_le_pow₀ (le_of_lt hgt))
      · exact ⟨i₀, Finset.mem_univ _, by
          have hpow : 1 < normSq z ^ m i₀ :=
            one_lt_pow₀ hgt (Nat.pos_iff_ne_zero.mp (hm i₀))
          nlinarith⟩
    linarith

end Matrix
