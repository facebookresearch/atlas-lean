/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.SpecificLimits.CriticalPowerTower
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.NormNum

open Real Filter
open scoped Topology

-- Jiří Lebl, Basic Analysis I, v6.3, §5.4, Exercise 5.4.1, p. 211: differentiate x^p for a
-- fixed real exponent on the positive ray, and b^x on the whole line for a positive fixed base.
example (p b : ℝ) (hb : 0 < b) :
    (∀ x : ℝ, 0 < x → HasDerivAt (fun t : ℝ => t ^ p) (p * x ^ (p - 1)) x) ∧
    ∀ x : ℝ, HasDerivAt (fun t : ℝ => b ^ t) (b ^ x * log b) x :=
  ⟨fun _ hx => hasDerivAt_rpow_const (Or.inl hx.ne'),
    fun x => (hasStrictDerivAt_const_rpow hb x).hasDerivAt⟩

-- The actual finite towers starting at 1 approach e, and the reciprocal-height scale is sharp.
example : let F := fun t : ℝ => exp (1 / exp 1) ^ t
    Tendsto (fun n : ℕ => F^[n] 1) atTop (𝓝 (exp 1)) ∧
      Tendsto (fun n : ℕ => n * (exp 1 - F^[n] 1)) atTop (𝓝 (2 * exp 1)) := by
  intro F
  have h (n : ℕ) := Function.iterate_succ_apply' F n (1 : ℝ)
  have hlt : F^[0] 1 < exp 1 := one_lt_exp_iff.mpr zero_lt_one
  exact ⟨(critical_tower_basin h).1.mpr hlt.le, tendsto_nat_mul_critical_tower_gap h hlt⟩

-- Exactly at e the tower is constant: including the boundary in the 2e rate would be false.
example : let F := fun t : ℝ => exp (1 / exp 1) ^ t
    ¬ Tendsto (fun n : ℕ => n * (exp 1 - F^[n] (exp 1))) atTop (𝓝 (2 * exp 1)) := by
  intro F
  have hf : Function.IsFixedPt F (exp 1) := by
    change exp (1 / exp 1) ^ exp 1 = exp 1
    rw [rpow_def_of_pos (exp_pos _) _, log_exp]; congr 1; field_simp
  have he (n : ℕ) : F^[n] (exp 1) = exp 1 := hf.iterate n
  simp only [he, sub_self, mul_zero]
  intro ht
  have := tendsto_nhds_unique ht (tendsto_const_nhds (x := (0 : ℝ)))
  linarith [exp_pos 1]

-- Starting one unit above e gives divergence; it cannot also give the lower-side limit.
example : let F := fun t : ℝ => exp (1 / exp 1) ^ t
    Tendsto (fun n : ℕ => F^[n] (exp 1 + 1)) atTop atTop ∧
      ¬ Tendsto (fun n : ℕ => F^[n] (exp 1 + 1)) atTop (𝓝 (exp 1)) := by
  intro F
  have h (n : ℕ) := Function.iterate_succ_apply' F n (exp 1 + 1)
  have hb := critical_tower_basin (x := fun n => F^[n] (exp 1 + 1)) h
  exact ⟨hb.2.mpr (by change exp 1 < exp 1 + 1; linarith), fun ht => by
    have he := hb.1.mp ht; change exp 1 + 1 ≤ exp 1 at he; linarith⟩
