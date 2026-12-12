/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.PeriodicTilingConjecture.Sudoku.Basic

/-!
# Pseudo-affine functions

Section 9 of R. Greenfeld and T. Tao, *A counterexample to the periodic tiling conjecture*,
Ann. of Math. 200 (2024): a pseudo-affine function (9.1) is a function `ℤ² → ℤ/qℤ`, `q = 2^s`, of
the form `Ψ(n, m) = A n + B m + C + D (q/4) m (m - n)`. We take integer coefficients. Such a
function is affine along every non-vertical line, and when `B` is odd, a shear of it vanishes
exactly on `ℤ × qℤ` (the algebra behind Proposition 9.6).
-/

@[expose] public section

namespace MathlibExt.Combinatorics.PeriodicTiling.Sudoku

variable {s : ℕ}

/-- The **pseudo-affine function** (9.1) `Ψ(n, m) = A n + B m + C + D (q/4) m (m - n)` with
integer coefficients, as a function `ℤ² → ℤ/qℤ` for `q = 2^s`. -/
def pseudoAffine (s : ℕ) (A B C D : ℤ) (n m : ℤ) : ZMod (2 ^ s) :=
  ((A * n + B * m + C + D * 2 ^ (s - 2) * (m * (m - n)) : ℤ) : ZMod (2 ^ s))

/-- Translating a pseudo-affine function gives a pseudo-affine function with the same quadratic
coefficient. -/
theorem pseudoAffine_sub (A B C D n₀ m₀ : ℤ) : ∃ A' B' C' : ℤ, ∀ n m : ℤ,
    pseudoAffine s A B C D (n - n₀) (m - m₀) = pseudoAffine s A' B' C' D n m := by
  refine ⟨A + D * 2 ^ (s - 2) * m₀, B + D * 2 ^ (s - 2) * (n₀ - 2 * m₀),
    -A * n₀ - B * m₀ + C + D * 2 ^ (s - 2) * (m₀ * (m₀ - n₀)), fun n m => ?_⟩
  unfold pseudoAffine
  congr 1
  ring

/-- Multiplying a pseudo-affine function by an integer. -/
theorem intCast_mul_pseudoAffine (b A B C D n m : ℤ) :
    (b : ZMod (2 ^ s)) * pseudoAffine s A B C D n m =
      pseudoAffine s (b * A) (b * B) (b * C) (b * D) n m := by
  unfold pseudoAffine
  push_cast
  ring

/-- A pseudo-affine function is affine along every non-vertical line `m = j n + i`. -/
theorem pseudoAffine_line (hs : 2 ≤ s) (A B C D j i : ℤ) :
    ∃ α β : ZMod (2 ^ s), ∀ n : ℤ, pseudoAffine s A B C D n (j * n + i) = α * n + β := by
  obtain ⟨k, rfl⟩ : ∃ k, s = k + 2 := ⟨s - 2, by omega⟩
  obtain ⟨t, ht⟩ := Int.even_mul_pred_self j
  have h0 := two_pow_eq_zero (s := k + 2)
  refine ⟨A + B * j + D * 2 ^ k * (2 * j - 1) * i + D * t * 2 ^ (k + 1),
    B * i + C + D * 2 ^ k * i ^ 2, fun n => ?_⟩
  obtain ⟨u, hu⟩ := Int.even_mul_pred_self n
  have ht' : ((j : ZMod (2 ^ (k + 2)))) * (j - 1) = t + t := by
    have h := congrArg (Int.cast : ℤ → ZMod (2 ^ (k + 2))) ht; push_cast at h; exact h
  have hu' : ((n : ZMod (2 ^ (k + 2)))) * (n - 1) = u + u := by
    have h := congrArg (Int.cast : ℤ → ZMod (2 ^ (k + 2))) hu; push_cast at h; exact h
  unfold pseudoAffine
  simp only [Nat.add_sub_cancel]
  push_cast
  linear_combination (D * 2 ^ k * n ^ 2) * ht' + (D * t * 2 ^ (k + 1)) * hu' + (D * t * u) * h0

/-- If the vertical coefficient `B` is even, then a pseudo-affine function is `q/2`-periodic in
the vertical direction. -/
theorem pseudoAffine_add_half (hs : 3 ≤ s) {A B C D : ℤ} (hB : Even B) (n m : ℤ) :
    pseudoAffine s A B C D n (m + 2 ^ (s - 1)) = pseudoAffine s A B C D n m := by
  obtain ⟨k, rfl⟩ : ∃ k, s = k + 3 := ⟨s - 3, by omega⟩
  obtain ⟨b, rfl⟩ := hB
  have h0 := two_pow_eq_zero (s := k + 3)
  unfold pseudoAffine
  have e1 : k + 3 - 2 = k + 1 := by omega
  have e2 : k + 3 - 1 = k + 2 := by omega
  rw [e1, e2]
  push_cast
  linear_combination (b + D * 2 ^ k * (2 * m + 2 ^ (k + 2) - n)) * h0

/-- With `B = 1` (and `s ≥ 4`), a pseudo-affine function vanishes along some line
`m = a n + c` (the computation (9.4) in the proof of Proposition 9.6). -/
theorem exists_zero_line_one (hs : 4 ≤ s) (A C D : ℤ) :
    ∃ a c : ℤ, ∀ n : ℤ, pseudoAffine s A 1 C D n (a * n + c) = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, s = k + 4 := ⟨s - 4, by omega⟩
  obtain ⟨t, ht⟩ := Int.even_mul_pred_self (A + 1)
  have h0 := two_pow_eq_zero (s := k + 4)
  refine ⟨-A - (D * 2 ^ (k + 2) * (2 * A + 1) * C + D * 2 ^ (k + 3) * t),
    -C - D * 2 ^ (k + 2) * C ^ 2, fun n => ?_⟩
  obtain ⟨u, hu⟩ := Int.even_mul_pred_self n
  have ht' : ((A : ZMod (2 ^ (k + 4))) + 1) * (A + 1 - 1) = t + t := by
    have h := congrArg (Int.cast : ℤ → ZMod (2 ^ (k + 4))) ht; push_cast at h; exact h
  have hu' : ((n : ZMod (2 ^ (k + 4)))) * (n - 1) = u + u := by
    have h := congrArg (Int.cast : ℤ → ZMod (2 ^ (k + 4))) hu; push_cast at h; exact h
  unfold pseudoAffine
  have e1 : k + 4 - 2 = k + 2 := by omega
  rw [e1]
  push_cast
  set w : ZMod (2 ^ (k + 4)) := D * 2 ^ k * (2 * A + 1) * C * n + D * 2 ^ (k + 1) * t * n +
    D * 2 ^ k * C ^ 2 with hw
  set Y : ZMod (2 ^ (k + 4)) := A * n + C with hY
  linear_combination (D * 2 ^ (k + 2) * n ^ 2) * ht' + (D * 2 ^ (k + 3) * t) * hu' +
    (D * w * (2 * Y + n + 4 * w) + D * t * u) * h0

/-- If the vertical coefficient `B` is odd (and `s ≥ 4`), then a pseudo-affine function vanishes
along some line `m = a n + c`. -/
theorem exists_zero_line (hs : 4 ≤ s) {A B C D : ℤ} (hB : Odd B) :
    ∃ a c : ℤ, ∀ n : ℤ, pseudoAffine s A B C D n (a * n + c) = 0 := by
  obtain ⟨w, hw⟩ := (isUnit_intCast_of_odd (s := s) hB).exists_left_inv
  set b₀ : ℤ := (w.val : ℤ) with hb₀
  have hb : (b₀ : ZMod (2 ^ s)) * B = 1 := by
    rw [hb₀, Int.cast_natCast, ZMod.natCast_zmod_val]; exact hw
  obtain ⟨a, c, h⟩ := exists_zero_line_one (s := s) hs (b₀ * A) (b₀ * C) (b₀ * D)
  refine ⟨a, c, fun n => ?_⟩
  have h1 := h n
  have h2 := intCast_mul_pseudoAffine (s := s) b₀ A B C D n (a * n + c)
  have h3 : pseudoAffine s (b₀ * A) (b₀ * B) (b₀ * C) (b₀ * D) n (a * n + c) =
      pseudoAffine s (b₀ * A) 1 (b₀ * C) (b₀ * D) n (a * n + c) := by
    unfold pseudoAffine
    push_cast
    rw [hb]
  rw [h3, h1] at h2
  have : (B : ZMod (2 ^ s)) * ((b₀ : ZMod (2 ^ s)) * pseudoAffine s A B C D n (a * n + c)) = 0 := by
    rw [h2, mul_zero]
  rwa [← mul_assoc, mul_comm (B : ZMod (2 ^ s)), hb, one_mul] at this

/-- Shearing a pseudo-affine function along a zero line: the identity
`Ψ(n, m + a n + c) = Ψ(n, a n + c) + m (B + D (q/4) (m - n) + 2 D (q/4) (a n + c))`. -/
theorem pseudoAffine_shear (A B C D a c n m : ℤ) :
    pseudoAffine s A B C D n (m + a * n + c) = pseudoAffine s A B C D n (a * n + c) +
      (m : ZMod (2 ^ s)) *
        ((B + D * 2 ^ (s - 2) * (m - n) + 2 * D * 2 ^ (s - 2) * (a * n + c) : ℤ) :
          ZMod (2 ^ s)) := by
  unfold pseudoAffine
  push_cast
  ring

/-- **Normal form algebra** (Proposition 9.6): if `B` is odd and `s ≥ 4`, then after a shear
`m ↦ m + a n + c` and multiplication by an odd `b`, a pseudo-affine function becomes
`m + D' (q/4) m (m - n)`, and the sheared function vanishes exactly when `q ∣ m`. -/
theorem exists_normalForm (hs : 4 ≤ s) {A B C D : ℤ} (hB : Odd B) :
    ∃ a c b D' : ℤ, Odd b ∧ ∀ n m : ℤ,
      (pseudoAffine s A B C D n (m + a * n + c) ≠ 0 ↔ (m : ZMod (2 ^ s)) ≠ 0) ∧
      (b : ZMod (2 ^ s)) * pseudoAffine s A B C D n (m + a * n + c) =
        pseudoAffine s 0 1 0 D' n m := by
  obtain ⟨a, c, hz⟩ := exists_zero_line (A := A) (C := C) (D := D) hs hB
  obtain ⟨k, rfl⟩ : ∃ k, s = k + 4 := ⟨s - 4, by omega⟩
  have e1 : k + 4 - 2 = k + 2 := by omega
  have h0 := two_pow_eq_zero (s := k + 4)
  -- the odd coefficient `B + 2 D (q/4) (a + c)` and its inverse
  have hBt : Odd (B + 2 * D * 2 ^ (k + 2) * (a + c)) :=
    hB.add_even ⟨D * 2 ^ (k + 2) * (a + c), by ring⟩
  obtain ⟨w, hw⟩ := (isUnit_intCast_of_odd (s := k + 4) hBt).exists_left_inv
  set b : ℤ := (w.val : ℤ) with hb
  have hbB : (b : ZMod (2 ^ (k + 4))) * ((B + 2 * D * 2 ^ (k + 2) * (a + c) : ℤ)) = 1 := by
    rw [hb, Int.cast_natCast, ZMod.natCast_zmod_val]; exact hw
  have hbodd : Odd b := by
    have h1 : ((b * (B + 2 * D * 2 ^ (k + 2) * (a + c)) : ℤ) : ZMod (2 ^ (k + 4))) =
        ((1 : ℤ) : ZMod (2 ^ (k + 4))) := by push_cast at hbB ⊢; exact hbB
    have h2 := (odd_iff_of_intCast_eq (by omega) h1).mpr odd_one
    exact (Int.odd_mul.mp h2).1
  refine ⟨a, c, b, b * D * (1 - 2 * a), hbodd, fun n m => ⟨?_, ?_⟩⟩
  · rw [pseudoAffine_shear, hz, zero_add]
    have hU : Odd (B + D * 2 ^ (k + 4 - 2) * (m - n) + 2 * D * 2 ^ (k + 4 - 2) * (a * n + c)) := by
      rw [e1]
      exact (hB.add_even ⟨D * 2 ^ (k + 1) * (m - n), by ring⟩).add_even
        ⟨D * 2 ^ (k + 2) * (a * n + c), by ring⟩
    constructor
    · intro h hm; exact h (by rw [hm, zero_mul])
    · intro hm h
      rw [mul_comm] at h
      exact hm (eq_zero_of_odd_mul_eq_zero hU h)
  · rw [pseudoAffine_shear, hz, zero_add]
    obtain ⟨v, hv⟩ := Int.even_mul_pred_self m
    have hv' : ((m : ZMod (2 ^ (k + 4)))) * (m - 1) = v + v := by
      have h := congrArg (Int.cast : ℤ → ZMod (2 ^ (k + 4))) hv; push_cast at h; exact h
    unfold pseudoAffine
    rw [e1]
    push_cast
    push_cast at hbB
    linear_combination m * hbB +
      (b * 2 * a * D * 2 ^ (k + 2)) * hv' + (b * a * D * v) * h0

/-- The normal form `m ↦ m + D (q/4) m (m - n)` is injective on `ℤ/qℤ` in each column. -/
theorem eq_of_pseudoAffine_normal_eq (hs : 3 ≤ s) (D n m m' : ℤ)
    (h : pseudoAffine s 0 1 0 D n m = pseudoAffine s 0 1 0 D n m') :
    (m : ZMod (2 ^ s)) = m' := by
  obtain ⟨k, rfl⟩ : ∃ k, s = k + 3 := ⟨s - 3, by omega⟩
  have e1 : k + 3 - 2 = k + 1 := by omega
  have hU : Odd (1 + D * 2 ^ (k + 1) * (m + m' - n)) :=
    odd_one.add_even ⟨D * 2 ^ k * (m + m' - n), by ring⟩
  have : ((1 + D * 2 ^ (k + 1) * (m + m' - n) : ℤ) : ZMod (2 ^ (k + 3))) *
      ((m : ZMod (2 ^ (k + 3))) - m') = 0 := by
    unfold pseudoAffine at h
    rw [e1] at h
    push_cast at h ⊢
    linear_combination h
  exact sub_eq_zero.mp (eq_zero_of_odd_mul_eq_zero hU this)

/-- Along the diagonal `m = n + i`, the normal form is the affine function
`(1 + D (q/4) i) n + i (1 + D (q/4) i)`. -/
theorem pseudoAffine_normal_diag (D n i : ℤ) :
    pseudoAffine s 0 1 0 D n (n + i) =
      ((1 + D * 2 ^ (s - 2) * i : ℤ) : ZMod (2 ^ s)) * n +
        ((i * (1 + D * 2 ^ (s - 2) * i) : ℤ) : ZMod (2 ^ s)) := by
  unfold pseudoAffine
  push_cast
  ring

end MathlibExt.Combinatorics.PeriodicTiling.Sudoku
