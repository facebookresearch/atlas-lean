/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Approximation.SparseRecoveryRIP
import Mathlib.Tactic.NormNum

open Finset Matrix MathlibExt.Analysis.Approximation.SparseRestrictedIsometry
  MathlibExt.Analysis.Approximation.SparseRecoveryRIPWanted

namespace MathlibExtTest.Analysis.Approximation.SparseRecoveryRIP

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m s : ℕ} {Φ : Matrix (Fin m) ι ℝ}
  {δ : ℝ} (hs : 1 ≤ s) (hΦ : HasRIP Φ (2 * s) δ) (hδ : δ < √2 - 1)
  {x xhat : ι → ℝ} (hfeas : Φ *ᵥ xhat = Φ *ᵥ x)
  (hmin : ∀ w : ι → ℝ, Φ *ᵥ w = Φ *ᵥ x → ∑ j, |xhat j| ≤ ∑ j, |w j|)
  {S : Finset ι} (hS : #S ≤ s)

-- A single omitted coefficient controls the whole recovery error.
example {k : ι} (hk : k ∉ S) (hx : ∀ j ∉ S, j ≠ k → x j = 0) :
    ∑ j, |xhat j - x j| ≤
      2 * (1 + √2 * δ / (1 - δ)) / (1 - √2 * δ / (1 - δ)) * |x k| := by
  have htail : ∑ j ∈ Sᶜ, |x j| = |x k| :=
    sum_eq_single_of_mem k (mem_compl.mpr hk) fun j hj hjk => by
      simp [hx j (mem_compl.mp hj) hjk]
  simpa only [htail] using sum_abs_sub_le_of_hasRIP hs hΦ hδ hfeas hmin hS

-- Noisy recovery with a vanishing tail: the error is at most the noise term.
example {y z : Fin m → ℝ} (hy : y = Φ *ᵥ x + z) {ε : ℝ}
    (hz : √(∑ i, z i ^ 2) ≤ ε) (hfeasN : √(∑ i, (y - Φ *ᵥ xhat) i ^ 2) ≤ ε)
    (hminN : ∀ w : ι → ℝ, √(∑ i, (y - Φ *ᵥ w) i ^ 2) ≤ ε → ∑ j, |xhat j| ≤ ∑ j, |w j|)
    (hx : ∀ j ∉ S, x j = 0) :
    √(∑ j, (xhat j - x j) ^ 2) ≤
      2 * (2 * √(1 + δ) / (1 - δ)) / (1 - √2 * δ / (1 - δ)) * ε := by
  have htail : ∑ j ∈ Sᶜ, |x j| = 0 :=
    sum_eq_zero fun j hj => by simp [hx j (mem_compl.mp hj)]
  have hbound := sqrt_sum_sq_sub_le_of_hasRIP_of_noisy hs hΦ hδ hy hz hfeasN hminN hS
  rw [htail, mul_zero, zero_add] at hbound
  exact hbound

-- A single omitted coefficient plus noise controls the noisy recovery error.
example {k : ι} (hk : k ∉ S) (hx : ∀ j ∉ S, j ≠ k → x j = 0)
    {y z : Fin m → ℝ} (hy : y = Φ *ᵥ x + z) {ε : ℝ}
    (hz : √(∑ i, z i ^ 2) ≤ ε) (hfeasN : √(∑ i, (y - Φ *ᵥ xhat) i ^ 2) ≤ ε)
    (hminN : ∀ w : ι → ℝ, √(∑ i, (y - Φ *ᵥ w) i ^ 2) ≤ ε → ∑ j, |xhat j| ≤ ∑ j, |w j|) :
    √(∑ j, (xhat j - x j) ^ 2) ≤
      2 * (1 + √2 * δ / (1 - δ)) / (1 - √2 * δ / (1 - δ)) / √s * |x k| +
        2 * (2 * √(1 + δ) / (1 - δ)) / (1 - √2 * δ / (1 - δ)) * ε := by
  have htail : ∑ j ∈ Sᶜ, |x j| = |x k| :=
    sum_eq_single_of_mem k (mem_compl.mpr hk) fun j hj hjk => by
      simp [hx j (mem_compl.mp hj) hjk]
  simpa only [htail] using
    sqrt_sum_sq_sub_le_of_hasRIP_of_noisy hs hΦ hδ hy hz hfeasN hminN hS

-- If the tail vanishes, every coordinate of the minimizer agrees with the signal.
example (hx : ∀ j ∉ S, x j = 0) : xhat = x := by
  have htail : ∑ j ∈ Sᶜ, |x j| = 0 :=
    sum_eq_zero fun j hj => by simp [hx j (mem_compl.mp hj)]
  have hbound := sum_abs_sub_le_of_hasRIP hs hΦ hδ hfeas hmin hS
  rw [htail, mul_zero] at hbound
  have hzero := hbound.antisymm (sum_nonneg fun j _ => abs_nonneg (xhat j - x j))
  funext j
  have := (sum_eq_zero_iff_of_nonneg (fun k _ => abs_nonneg (xhat k - x k))).mp hzero j (mem_univ j)
  exact sub_eq_zero.mp (abs_eq_zero.mp this)

-- For the identity measurement, the recovered signal is forced to be x = (-3).
-- With S empty and δ = 0, the entire omitted mass is 3 and the scaled bound is 6.
example : √(∑ j : Fin 1, ((fun _ : Fin 1 => (-3 : ℝ)) j - (-3)) ^ 2) = 0 ∧
    2 * (1 + √2 * 0 / (1 - 0)) / (1 - √2 * 0 / (1 - 0)) / √1 *
      ∑ j ∈ (∅ : Finset (Fin 1))ᶜ, |(fun _ : Fin 1 => (-3 : ℝ)) j| = 6 := by
  norm_num [Fin.sum_univ_one]

-- Client of the theorem: exact feasibility under the identity forces the competing vector.
example (hΦ : HasRIP (1 : Matrix (Fin 1) (Fin 1) ℝ) (2 * 1) 0) :
    √(∑ j : Fin 1, ((fun _ : Fin 1 => (-3 : ℝ)) j - (-3)) ^ 2) ≤ 6 := by
  let x : Fin 1 → ℝ := fun _ => -3
  have hδ : (0 : ℝ) < √2 - 1 := by
    rw [sub_pos, Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 1)]
    norm_num
  have hmin (w : Fin 1 → ℝ) (hw : (1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ w = 1 *ᵥ x) :
      ∑ j, |x j| ≤ ∑ j, |w j| := by
    simp only [one_mulVec] at hw
    simp [hw]
  have h := sqrt_sum_sq_sub_le_of_hasRIP (s := 1) (by norm_num) hΦ hδ
    (x := x) (xhat := x) rfl hmin (S := ∅) (by simp)
  convert h using 1
  norm_num [x, Fin.sum_univ_one]

end MathlibExtTest.Analysis.Approximation.SparseRecoveryRIP
