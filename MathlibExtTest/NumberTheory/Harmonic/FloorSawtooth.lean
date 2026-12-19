/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.NumberTheory.Harmonic.FloorSawtooth
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Filter Real Set
open scoped Topology

-- Jiří Lebl, Basic Analysis I, v6.3, §5.4, Exercise 5.4.6(a), p. 212: the two finite sums
-- bracket log n, with different endpoints in the two sums.
example (n : ℕ) (hn : 2 ≤ n) :
    (∑ k ∈ Finset.Ioc 1 n, (k : ℝ)⁻¹) ≤ log n ∧ log n ≤ ∑ k ∈ Finset.Icc 1 (n - 1), (k : ℝ)⁻¹ := by
  have hsum (m : ℕ) : (harmonic m : ℝ) = ∑ k ∈ Finset.Icc 1 m, (k : ℝ)⁻¹ := by
    simp [harmonic_eq_sum_Icc]
  constructor
  · have he := (Finset.Icc 1 n).sum_erase_add (fun k => (k : ℝ)⁻¹)
      (Finset.left_mem_Icc.mpr (by omega))
    rw [Finset.Icc_erase_left, ← hsum] at he
    norm_num at he; linarith [harmonic_le_one_add_log n]
  · rw [← hsum]
    simpa [Nat.sub_add_cancel (show 1 ≤ n by omega)] using log_add_one_le_harmonic (n - 1)

-- Part (b): the unscaled difference has a limit, namely the Euler–Mascheroni constant.
example : Tendsto (fun n : ℕ => (∑ k ∈ Finset.Icc 1 n, (k : ℝ)⁻¹) - log n) atTop
    (𝓝 eulerMascheroniConstant) := by
  simpa [harmonic_eq_sum_Icc] using Real.tendsto_harmonic_sub_log

-- Along a fixed phase the corrected formula predicts a definite limit even before taking
-- the union of all phases. At quarter-integers it is +1/4 rather than the integer value +1/2.
example : Tendsto (fun n : ℕ => ((n : ℝ) + 1 / 4) *
    ((harmonic ⌊(n : ℝ) + 1 / 4⌋₊ : ℝ) - log ((n : ℝ) + 1 / 4) - eulerMascheroniConstant))
      atTop (𝓝 (1 / 4)) := by
  have hx := tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 / 4 : ℝ)))
  have he := (Real.tendsto_harmonic_floor_sub_sawtooth.comp hx).add_const (1 / 4 : ℝ)
  have hfrac : Int.fract (1 / 4 : ℝ) = 1 / 4 := Int.fract_eq_self.mpr (by norm_num)
  simp only [Function.comp_apply, Int.fract_natCast_add, hfrac,
    show (1 / 2 - 1 / 4 : ℝ) = 1 / 4 by norm_num, sub_add_cancel, zero_add] at he
  exact he

-- The lower endpoint is a cluster value, even though no fractional part equals one.
-- Consequently there is no constant first-order correction valid on the real ray.
example : ¬ ∃ c : ℝ, Tendsto (fun x : ℝ =>
    x * ((harmonic ⌊x⌋₊ : ℝ) - log x - eulerMascheroniConstant)) atTop (𝓝 c) := by
  rintro ⟨c, h⟩
  have eq (y : ℝ) (hy : y ∈ Icc (-(1 / 2)) (1 / 2)) : y = c := by
    obtain ⟨x, he, hx⟩ := ((Real.mapClusterPt_harmonic_floor_iff y).mpr hy).exists_seq_tendsto
    exact tendsto_nhds_unique he (h.comp hx)
  have h₁ := eq (-(1 / 2)) (by norm_num [mem_Icc]); have h₂ := eq (1 / 2) (by norm_num [mem_Icc])
  linarith

-- In particular no sequence going to +∞ can produce a scaled-error limit of 3/4.
example (x : ℕ → ℝ) (hx : Tendsto x atTop atTop) : ¬ Tendsto (fun n =>
    x n * ((harmonic ⌊x n⌋₊ : ℝ) - log (x n) - eulerMascheroniConstant)) atTop (𝓝 (3 / 4)) := by
  intro he
  have hy := (Real.mapClusterPt_harmonic_floor_iff (3 / 4)).mp
    (MapClusterPt.of_comp hx he.mapClusterPt)
  linarith [hy.2]
