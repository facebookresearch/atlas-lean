/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stability of two coupled finite-difference equations

Subtracting the equations controls the variation of the gap between the two components. Summing
once more and using the boundary values controls both components in the maximum norm.
-/

@[expose] public section

namespace FiniteDifference

private theorem accumulate {m : ℕ} {E : ℝ} {f : ℕ → ℝ}
    (hf : ∀ i < m, |f (i + 1) - f i| ≤ E) {k : ℕ} (hk : k ≤ m) :
    |f k - f 0| ≤ k * E := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc |f (k + 1) - f 0| ≤ |f (k + 1) - f k| + |f k - f 0| := abs_sub_le ..
      _ ≤ E + k * E := add_le_add (hf k hk) (ih (by omega))
      _ = (k + 1 : ℕ) * E := by push_cast; ring

/-- **Uniform stability for a two-component boundary problem.**
Let `m` be a natural number and `z,E ≥ 0` with `m z ≤ 1`.
Suppose `u,v` are real grid functions with `v(0) = 0` and `u(m) = 1`.
Suppose each forward difference of `u` differs from `z (u-v)` at its left endpoint by at most
`E`, and each forward difference of `v` differs from `z (u-v)` at its right endpoint by at most
`E`, on the `m` edges. At every `k ≤ m`, `u(k)` and `v(k)` differ from `(1+kz)/(1+mz)` and
`kz/(1+mz)`, respectively, by at most `6mE`.

Sources: derived here by telescoping the gap and imposing the two boundary values. -/
theorem coupled_boundary_stability {m : ℕ} {z E : ℝ} (hz : 0 ≤ z) (hE : 0 ≤ E)
    (hm : (m : ℝ) * z ≤ 1) {u v : ℕ → ℝ} (hv : v 0 = 0) (hu : u m = 1)
    (h₁ : ∀ i < m, |u (i + 1) - u i - z * (u i - v i)| ≤ E)
    (h₂ : ∀ i < m, |v (i + 1) - v i - z * (u (i + 1) - v (i + 1))| ≤ E)
    {k : ℕ} (hk : k ≤ m) :
    |u k - (1 + k * z) / (1 + m * z)| ≤ 6 * m * E ∧
      |v k - (k * z) / (1 + m * z)| ≤ 6 * m * E := by
  let g i := u i - v i
  have hgstep (i : ℕ) (hi : i < m) : |g (i + 1) - g i| ≤ 2 * E := by
    have h := abs_sub_le (u (i + 1) - u i - z * g i) 0
      (v (i + 1) - v i - z * g (i + 1))
    rw [sub_zero, abs_sub_comm 0, sub_zero] at h
    have he : u (i + 1) - u i - z * g i - (v (i + 1) - v i - z * g (i + 1)) =
        (1 + z) * (g (i + 1) - g i) := by dsimp [g]; ring
    rw [he, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 + z)] at h
    nlinarith [h₁ i hi, h₂ i hi, mul_nonneg hz (abs_nonneg (g (i + 1) - g i))]
  have hg (j : ℕ) (hj : j ≤ m) : |z * (g j - u 0)| ≤ 2 * E := by
    have h := accumulate hgstep hj
    have h0 : g 0 = u 0 := by simp [g, hv]
    rw [h0] at h
    have hj' : (j : ℝ) * z ≤ 1 := (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hz).trans hm
    rw [abs_mul, abs_of_nonneg hz]
    nlinarith [mul_le_mul_of_nonneg_left h hz, mul_le_mul_of_nonneg_right hj' hE]
  have tracks (f : ℕ → ℝ) (hd : ∀ i < m, |f (i + 1) - f i - z * u 0| ≤ 3 * E)
      (j : ℕ) (hj : j ≤ m) : |f j - f 0 - j * z * u 0| ≤ 3 * m * E := by
    let t i := f i - i * z * u 0
    have hstep (i : ℕ) (hi : i < m) : |t (i + 1) - t i| ≤ 3 * E := by
      convert hd i hi using 1
      dsimp [t]
      push_cast
      ring_nf
    have h := accumulate hstep hj
    have he : t j - t 0 = f j - f 0 - j * z * u 0 := by simp [t]; ring
    rw [he] at h
    nlinarith [mul_le_mul_of_nonneg_right (show (j : ℝ) ≤ m by exact_mod_cast hj) hE]
  have step {a b : ℝ} (h : |a - z * b| ≤ E) (h' : |z * (b - u 0)| ≤ 2 * E) :
      |a - z * u 0| ≤ 3 * E := by
    have ht := abs_add_le (a - z * b) (z * (b - u 0))
    rw [show a - z * b + z * (b - u 0) = a - z * u 0 by ring] at ht
    linarith
  have hU := tracks u (fun i hi => step (h₁ i hi) (hg i (by omega)))
  have hV := tracks v (fun i hi => step (h₂ i hi) (hg (i + 1) hi))
  have he := hU m le_rfl
  rw [hu] at he
  have hn : 0 < 1 + (m : ℝ) * z := by positivity
  have finish {y s : ℝ} (hys : |y - s * u 0| ≤ 3 * m * E) (hs : 0 ≤ s)
      (hs' : s ≤ 1 + m * z) : |y - s / (1 + m * z)| ≤ 6 * m * E := by
    let w := s / (1 + m * z)
    have hw : 0 ≤ w := div_nonneg hs hn.le
    have hw' : w ≤ 1 := (div_le_one hn).mpr hs'
    have heq : w * (1 + m * z) = s := div_mul_cancel₀ _ hn.ne'
    have h := abs_sub_le (y - s * u 0) 0 (w * (1 - u 0 - m * z * u 0))
    rw [sub_zero, abs_sub_comm 0, sub_zero, abs_mul, abs_of_nonneg hw] at h
    have ht : y - s * u 0 - w * (1 - u 0 - m * z * u 0) = y - w := by
      linear_combination u 0 * heq
    rw [ht] at h
    nlinarith [mul_le_mul_of_nonneg_left he hw,
      mul_le_mul_of_nonneg_right hw' (show 0 ≤ 3 * (m : ℝ) * E by positivity)]
  have hk' : (k : ℝ) * z ≤ m * z := mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hz
  constructor
  · apply finish (s := 1 + k * z) _ (by positivity) (by linarith)
    convert hU k hk using 1
    ring_nf
  · apply finish (s := k * z) _ (by positivity) (by linarith)
    simpa [hv] using hV k hk

end FiniteDifference
