/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Fourier.AddCircle.ShiftedGridExactness
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Tactic.NormNum

open AddCircle Finset Real

-- Jiří Lebl, Basic Analysis II, v6.3, §11.8, Exercise 11.8.1, p. 205. Start with frequency 2
-- (k = 1 in the book, n = 0 below). No differentiability claim is needed.
example : let u (n : ℕ) (x : ℝ) := (1 / 2 : ℝ) ^ (n + 1) * sin ((2 : ℝ) ^ (n + 1) * x)
    (∀ x, Summable fun n => |u n x|) ∧
    TendstoUniformly (fun N x => ∑ j ∈ range N, u j x) (fun x => ∑' n, u n x) Filter.atTop ∧
    Continuous (fun x => ∑' n, u n x) := by
  intro u
  have hs : Summable fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1) := by
    simpa only [pow_succ] using (summable_geometric_of_lt_one (by norm_num : 0 ≤ (1/2 : ℝ))
      (by norm_num : (1/2 : ℝ) < 1)).mul_right (1 / 2)
  have hb (n : ℕ) (x : ℝ) : ‖u n x‖ ≤ (1 / 2 : ℝ) ^ (n + 1) := by
    rw [Real.norm_eq_abs, show u n x = _ from rfl, abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (abs_sin_le_one _)
  exact ⟨fun x => hs.of_nonneg_of_le (fun n => abs_nonneg _) (fun n => hb n x),
    tendstoUniformly_tsum_nat hs hb, continuous_tsum (fun n => by dsimp [u]; fun_prop) hs hb⟩

variable {T : ℝ} [Fact (0 < T)]

-- The mode -3 is integrated by every translated grid of size at least 4.
example : ∀ N ≥ 4, ∀ x : AddCircle T,
    (∑ j ∈ range N, fourier (-3) (x + j • (↑(T / N) : AddCircle T))) / N =
      fourierCoeff (T := T) (fourier (-3)) 0 := by
  apply (all_shifted_grids_exact_iff (fourier (-3)) 4 (by decide)).mpr
  intro k hk; rw [fourierCoeff_fourier, Pi.single_eq_of_ne _]
  rintro rfl; norm_num at hk

-- Size 3 fails for that same mode because the nonzero frequency is divisible by 3.
example : ¬ ∀ x : AddCircle T,
    (∑ j ∈ range 3, fourier (-3) (x + j • (↑(T / 3) : AddCircle T))) / 3 =
      fourierCoeff (T := T) (fourier (-3)) 0 := by
  intro ht
  have h := ((shifted_grid_exact_iff (T := T) (fourier (-3)) 3 (by decide)).mp
    (by simpa using ht)) (-3) (by decide) (by decide)
  simp [fourierCoeff_fourier] at h

-- Requiring all grids of size at least two eliminates both signs of the second harmonic.
example (f : C(AddCircle T, ℂ))
    (h : ∀ N ≥ 2, ∀ x, (∑ j ∈ range N, f (x + j • (↑(T / N) : AddCircle T))) / N =
      fourierCoeff f 0) : fourierCoeff f 2 = 0 ∧ fourierCoeff f (-2) = 0 := by
  have hv := (all_shifted_grids_exact_iff f 2 (by decide)).mp h
  exact ⟨hv 2 (by decide), hv (-2) (by decide)⟩

-- The sine series above has signed dyadic frequencies. For any continuous function supported on
-- those frequencies in the Fourier domain, every translated three-point grid is exact.
example (f : C(AddCircle T, ℂ))
    (hf : ∀ k : ℤ, fourierCoeff f k ≠ 0 → ∃ m : ℕ, k.natAbs = 2 ^ m) :
    ∀ x : AddCircle T, (∑ j ∈ range 3, f (x + j • (↑(T / 3) : AddCircle T))) / 3 =
      fourierCoeff f 0 := by
  have he := (shifted_grid_exact_iff f 3 (by decide)).mpr
  apply_mod_cast he ?_
  intro k _ hd; by_contra hn; obtain ⟨m, hm⟩ := hf k hn
  have hd' : (3 : ℕ) ∣ 2 ^ m := hm ▸ Int.natAbs_dvd_natAbs.mpr hd
  exact (by decide : ¬ (3 : ℕ) ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hd')
