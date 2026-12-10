/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Star.Real

/-!
# Two positive roots of the trinomial x ^ n - c x ^ k + b

For `0 < k < n` and `b, c > 0`, the trinomial `x ^ n - c x ^ k + b` has two distinct positive
roots whenever `n ^ n b ^ (n - k) < (n - k) ^ (n - k) k ^ k c ^ n`: under this condition its minimum
on `(0, ∞)` is negative, while it is positive at `0` and at infinity.

## Main results

* `Real.exists_two_pos_roots_pow_sub_mul_pow_add`
-/

@[expose] public section

open Real Set

namespace Real

/-- If `0 < k < n`, `0 < b`, `0 < c` and `n ^ n * b ^ (n - k) < (n - k) ^ (n - k) * k ^ k * c ^ n`,
then `x ^ n - c * x ^ k + b` has two roots `0 < x₁ < x₂`. -/
theorem exists_two_pos_roots_pow_sub_mul_pow_add
    (n k : ℕ) (b c : ℝ)
    (hk : 0 < k) (hkn : k < n)
    (hb : 0 < b) (hc : 0 < c)
    (hyp : (n : ℝ) ^ n * b ^ (n - k) < ((n : ℝ) - (k : ℝ)) ^ (n - k) * (k : ℝ) ^ k * c ^ n) :
    ∃ x₁ x₂ : ℝ, 0 < x₁ ∧ 0 < x₂ ∧ x₁ < x₂ ∧
      x₁ ^ n - c * x₁ ^ k + b = 0 ∧ x₂ ^ n - c * x₂ ^ k + b = 0 := by
  have hn : 0 < n := by omega
  have hnk : 0 < n - k := by omega
  have hn_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hk_real : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hnk_real : (0 : ℝ) < (↑n - ↑k : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hkn)
  have hnk_ne : (↑n - ↑k : ℝ) ≠ 0 := ne_of_gt hnk_real
  have hnk_cast : (↑(n - k) : ℝ) = ↑n - (↑k : ℝ) := Nat.cast_sub (Nat.le_of_lt hkn)
  set f : ℝ → ℝ := fun x => x ^ n - c * x ^ k + b
  have hf_cont : Continuous f := by fun_prop
  have hf0 : f 0 = b := by simp [f, zero_pow hn.ne', zero_pow hk.ne']
  set α := c * ↑k / ↑n with hα_def
  have hα_pos : (0 : ℝ) < α := div_pos (mul_pos hc hk_real) hn_real
  set t := α ^ ((1 : ℝ) / (↑n - ↑k : ℝ)) with ht_def
  have ht_pos : (0 : ℝ) < t := rpow_pos_of_pos hα_pos _
  have ht_pow_nk : t ^ (n - k) = α := by
    have h : t ^ ((↑(n - k) : ℕ) : ℝ) = α := by
      rw [ht_def, ← rpow_mul (le_of_lt hα_pos), hnk_cast,
          div_mul_cancel₀ 1 hnk_ne, rpow_one]
    rwa [rpow_natCast] at h
  have ht_pow_n : t ^ n = t ^ k * α := by
    calc t ^ n = t ^ (k + (n - k)) := by congr 1; omega
    _ = t ^ k * t ^ (n - k) := pow_add t k (n - k)
    _ = t ^ k * α := by rw [ht_pow_nk]
  have hft_eq : f t = b - t ^ k * c * ((↑n - ↑k) / ↑n) := by
    simp only [f, ht_pow_n, hα_def]
    field_simp
    ring
  set v := t ^ k * c * ((↑n - ↑k) / ↑n) with hv_def
  have hv_pos : (0 : ℝ) < v := by
    apply mul_pos (mul_pos (pow_pos ht_pos k) hc)
    exact div_pos hnk_real hn_real
  have hcn : c ^ k * c ^ (n - k) = c ^ n := by rw [← pow_add]; congr 1; omega
  have hnn : (↑n : ℝ) ^ k * (↑n : ℝ) ^ (n - k) = (↑n : ℝ) ^ n := by
    rw [← pow_add]; congr 1; omega
  have hnn_v_pow : (↑n : ℝ) ^ n * v ^ (n - k) =
      (↑n - ↑k) ^ (n - k) * (↑k : ℝ) ^ k * c ^ n := by
    simp only [hv_def]
    rw [mul_pow, mul_pow, ← pow_mul, mul_comm k (n - k), pow_mul, ht_pow_nk, hα_def,
        div_pow, mul_pow, div_pow]
    rw [← hcn, ← hnn]
    field_simp
  have hb_pow_lt : b ^ (n - k) < v ^ (n - k) := by
    nlinarith [hnn_v_pow, pow_pos hn_real n]
  have hb_lt_v : b < v := lt_of_pow_lt_pow_left₀ (n - k) (le_of_lt hv_pos) hb_pow_lt
  have hft : f t < 0 := by rw [hft_eq]; linarith
  set M := t + c + 2 with hM_def
  have hM_pos : (0 : ℝ) < M := by linarith [ht_pos, hc]
  have hM_gt_t : t < M := by linarith [hc]
  have hM_gt_one : (1 : ℝ) < M := by linarith [ht_pos, hc]
  have hM_gt_c : c < M := by linarith [ht_pos]
  have hM_pow_gt_c : c < M ^ (n - k) := by
    calc c < M := hM_gt_c
    _ = M ^ 1 := (pow_one M).symm
    _ ≤ M ^ (n - k) := pow_le_pow_right₀ (le_of_lt hM_gt_one) hnk
  have hMn_gt : c * M ^ k < M ^ n := by
    have h : M ^ n = M ^ k * M ^ (n - k) := by
      rw [← pow_add]; congr 1; omega
    nlinarith [pow_pos hM_pos k, hM_pow_gt_c]
  have hfM : 0 < f M := by simp only [f]; linarith [hMn_gt]
  have h0t : (0 : ℝ) ≤ t := le_of_lt ht_pos
  have htM : t ≤ M := le_of_lt hM_gt_t
  have h0_mem1 : (0 : ℝ) ∈ Icc (f t) (f 0) :=
    ⟨le_of_lt hft, le_of_lt (show 0 < f 0 from hf0 ▸ hb)⟩
  have h0_mem2 : (0 : ℝ) ∈ Icc (f t) (f M) :=
    ⟨le_of_lt hft, le_of_lt hfM⟩
  have hroot1 : (0 : ℝ) ∈ f '' Icc 0 t :=
    intermediate_value_Icc' h0t hf_cont.continuousOn h0_mem1
  have hroot2 : (0 : ℝ) ∈ f '' Icc t M :=
    intermediate_value_Icc htM hf_cont.continuousOn h0_mem2
  obtain ⟨x₁, hx₁_mem, hx₁_eq⟩ := hroot1
  obtain ⟨x₂, hx₂_mem, hx₂_eq⟩ := hroot2
  have hx₁_pos : 0 < x₁ := by
    rcases eq_or_lt_of_le hx₁_mem.1 with h | h
    · exfalso
      have : f x₁ = f 0 := by congr 1; linarith
      rw [hx₁_eq, hf0] at this; linarith
    · exact h
  have hx₂_pos : 0 < x₂ := lt_of_lt_of_le ht_pos hx₂_mem.1
  have hx₁_lt_x₂ : x₁ < x₂ := by
    have hx₁_lt_t : x₁ < t := by
      rcases eq_or_lt_of_le hx₁_mem.2 with h | h
      · exfalso
        have : f t = 0 := by rw [← h]; exact hx₁_eq
        linarith
      · linarith
    have ht_lt_x₂ : t < x₂ := by
      rcases eq_or_lt_of_le hx₂_mem.1 with h | h
      · exfalso
        have : f t = 0 := by rw [h]; exact hx₂_eq
        linarith
      · exact h
    linarith
  exact ⟨x₁, x₂, hx₁_pos, hx₂_pos, hx₁_lt_x₂, hx₁_eq, hx₂_eq⟩

end Real
