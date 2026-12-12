/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Series.LacunaryConvergence
import Mathlib.Analysis.SpecificLimits.Normed

open Set RealSeries

-- A zero radius poses no problem even for growing coefficients and positive exponents.
example : ∃ n : ℕ → ℕ, 0 < n 0 ∧ StrictMono n ∧ ∀ k : ℕ, (k : ℝ) * 0 ^ n k ≤ 1 := by
  obtain ⟨n, hn, hs, -, hb⟩ := exists_doubling_exponents_le (fun k => (k : ℝ)) (fun _ => 0)
    (fun _ => 1) (fun _ => by simp) (fun _ => zero_lt_one)
  exact ⟨n, hn, hs, by simpa using hb⟩

-- The same exponents damp factorial coefficients both at 1/2 and at -3/4.
example : ∃ n : ℕ → ℕ, StrictMono n ∧
    Summable (fun k => |(k.factorial : ℝ) * (1 / 2 : ℝ) ^ n k|) ∧
    Summable (fun k => |(k.factorial : ℝ) * (-3 / 4 : ℝ) ^ n k|) := by
  obtain ⟨n, -, hinc, -, h⟩ := exists_doubling_exponents_uniformly_convergent
    (fun k => (k.factorial : ℝ))
  have hs := (h (3/4) (by constructor <;> norm_num)).1
  exact ⟨n, hinc, hs _ (by constructor <;> norm_num), hs _ (by constructor <;> norm_num)⟩

-- The fixed-radius theorem provides one sequence that works at both endpoints.
example : ∃ n : ℕ → ℕ, 0 < n 0 ∧ StrictMono n ∧
    Summable (fun k : ℕ => |(k : ℝ) * (-1 / 2 : ℝ) ^ n k|) ∧
    Summable (fun k : ℕ => |(k : ℝ) * (1 / 2 : ℝ) ^ n k|) := by
  obtain ⟨n, hpos, hmono, hs⟩ := exists_strictMono_exponents_summable_abs_on_Icc
    (fun k => (k : ℝ)) (r := 1 / 2) (by constructor <;> norm_num)
  exact ⟨n, hpos, hmono, hs _ (by constructor <;> norm_num), hs _ (by constructor <;> norm_num)⟩

-- One endpoint already prevents absolute convergence on the full closed interval.
example (n : ℕ → ℕ) : ¬ ∀ x ∈ Icc (-1 : ℝ) 1, Summable (fun k => |(1 : ℝ) * x ^ n k|) := by
  rw [summable_on_closed_unit_interval_iff]
  intro h
  have hsum : Summable (fun _ : ℕ => (1 : ℝ)) := by simpa using h
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hsum.tendsto_atTop_zero)

example (n : ℕ → ℕ) (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1) :
    Summable (fun k => |(1 / 2 : ℝ) ^ k * x ^ n k|) := by
  apply (summable_on_closed_unit_interval_iff (fun k => (1 / 2 : ℝ) ^ k) n).mpr _ x hx
  simpa using summable_geometric_two
