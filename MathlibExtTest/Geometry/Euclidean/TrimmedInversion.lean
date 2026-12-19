/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.Euclidean.TrimmedInversion
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! # Reciprocal rays, optimal trimming, and ties at the cutoff -/

open Set EuclideanGeometry
open scoped NNReal

namespace TrimmedInversionTest

private theorem inv_one (x : ℝ) : inversion (0 : ℝ) 1 x = 1 / x := by
  rw [inversion_def]
  simp only [Real.dist_eq, sub_zero, vsub_eq_sub, vadd_eq_add, add_zero, smul_eq_mul]
  by_cases hx : x = 0
  · simp [hx]
  · rw [div_pow, sq_abs, one_pow]; field_simp

-- Lebl I v6.3, §3.4, Exercises 3.4.3–4, p. 143: the positive ray with endpoint c>0
-- admits a Lipschitz constant; the ray with endpoint zero does not.
example (c : ℝ) (hc : 0 < c) : (∃ K, LipschitzOnWith K (fun x : ℝ ↦ 1 / x) (Ioi c)) ∧
    ¬ ∃ K, LipschitzOnWith K (fun x : ℝ ↦ 1 / x) (Ioi 0) := by
  have hfun : (fun x : ℝ ↦ 1 / x) = inversion (0 : ℝ) 1 := funext fun x ↦ (inv_one x).symm
  rw [hfun, exists_lipschitzOnWith_inversion_iff (c := (0 : ℝ)) (by simpa using hc.le.not_gt)
    one_ne_zero, exists_lipschitzOnWith_inversion_iff (c := (0 : ℝ)) (by simp) one_ne_zero]
  simpa [closure_Ioi] using hc.not_ge

private def p (i : ℕ) : ℝ := (i : ℝ) + 1

private theorem inj (N : ℕ) : InjOn p (Iio N) := by
  intro i _ j _ h; simpa [p] using h

private theorem away (i : ℕ) : p i ≠ 0 := by dsimp [p]; positivity

private theorem rad (i : ℕ) : dist (p i) 0 = (i : ℝ) + 1 := by
  rw [Real.dist_eq, sub_zero, abs_of_pos (by dsimp [p]; positivity)]
  rfl

private theorem sorted (N : ℕ) : MonotoneOn (fun i ↦ dist (p i) 0) (Iio N) := by
  intro i _ j _ h
  change dist (p i) 0 ≤ dist (p j) 0
  rw [rad, rad]; exact_mod_cast Nat.add_le_add_right h 1

private abbrev canTrim (m : ℕ) (K : ℝ≥0) := ∃ D : Finset ℕ, D.card ≤ m ∧
  LipschitzOnWith K (inversion (0 : ℝ) 1) (p '' {i | i < 4 ∧ i ∉ D})

-- On 1,2,3,4 the untrimmed bound is 1/2; allowing one deletion improves it to 1/6,
-- but not to 1/7. The largest radius four does not set either constant.
example : canTrim 0 (1 / 2) ∧ ¬ canTrim 0 (1 / 3) ∧ canTrim 1 (1 / 6) ∧ ¬ canTrim 1 (1 / 7) := by
  have ht (m : ℕ) (hm : m + 2 ≤ 4) (K : ℝ≥0) := exists_trim_lipschitzOnWith_inversion_iff p 0 hm
    (inj _) (fun i _ ↦ away i) (sorted _) 1 K
  simp only [canTrim, ht 0 (by decide), ht 1 (by decide), rad]; norm_num

-- A feasible deletion at the sharp bound really must remove the index of 1.
example (D : Finset ℕ) (hd : D.card ≤ 1)
    (hD : LipschitzOnWith (1 / 6 : ℝ≥0) (inversion (0 : ℝ) 1) (p '' {i | i < 4 ∧ i ∉ D})) :
    D = {0} := by
  have H := trim_eq_prefix_of_lipschitzOnWith_inversion p 0 (m := 1) (N := 4) (by decide)
    (inj _) (fun i _ ↦ away i) (sorted _) (fun i hi ↦ by
      obtain rfl : i = 0 := by omega
      rw [rad, rad]; norm_num) one_ne_zero (K := (1 / 6 : ℝ≥0))
      (by rw [rad, rad]; norm_num) hd hD
  simpa using H

-- With tied nearest radii, either nearest point can be discarded: both remaining pairs
-- on {-1,1,2} admit K=1/2. Distinct points need not have distinct radii.
example : LipschitzOnWith (1 / 2) (inversion (0 : ℝ) 1) ({-1, 2} : Set ℝ) ∧
    LipschitzOnWith (1 / 2) (inversion (0 : ℝ) 1) ({1, 2} : Set ℝ) := by
  constructor <;> apply lipschitzOnWith_iff_dist_le_mul.mpr <;>
    rintro x hx y hy <;> simp only [mem_insert_iff, mem_singleton_iff] at hx hy <;>
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num [inv_one, Real.dist_eq]

-- Radius zero is an essential exception to the closure criterion: its inversion is constant.
example : LipschitzOnWith 0 (inversion (0 : ℝ) 0) (Ioi (0 : ℝ)) ∧ (0 : ℝ) ∈ closure (Ioi 0) := by
  constructor
  · apply lipschitzOnWith_iff_dist_le_mul.mpr
    simp
  · simp [closure_Ioi]

end TrimmedInversionTest
