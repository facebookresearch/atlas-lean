/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Greedy.CacheOblivious
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Linarith

/-! # Cache complexity and cache-oblivious execution regressions -/

namespace Cslib.Algorithms.Lean.IdealCache.Tests

open CacheAlgorithm Filter

private def narrow : Config := ⟨2, 1, by decide, by decide⟩
private def wide : Config := ⟨2, 2, by decide, by decide⟩

-- Three steps: one register-only step, then two separate word accesses, then halt.
private def scan (a b : ℕ) : TracedRAM Unit ℕ where
  initial _ := 0
  step
    | 0 => some ([], 1)
    | 1 => some ([a], 2)
    | 2 => some ([b], 3)
    | _ => none

private theorem scan_trace (C : Config) (a b : ℕ) :
    (oblivious (scan a b)).trace C () 3 = some [[], [a], [b]] := by
  simp only [trace_oblivious_succ, trace_oblivious_zero, scan, Option.isNone_none, ite_true]
  rfl

example : (oblivious (scan 0 1)).trace narrow () 2 = none := by
  simp only [trace_oblivious_succ, trace_oblivious_zero, scan, Option.isNone_some, Bool.false_eq_true,
    ite_false]
  rfl

-- The same two addresses fit into one wide line but are in two different narrow lines.
example : (oblivious (scan 0 1)).trace narrow () 3 = some [[], [0], [1]] ∧
    narrow.executionCosts [[], [0], [1]] = (3, 2) := by
  exact ⟨scan_trace .., narrow.executionCosts_two _ 0 1 rfl⟩

example : (oblivious (scan 0 1)).trace wide () 3 = some [[], [0], [1]] ∧
    wide.executionCosts [[], [0], [1]] = (3, 1) := by
  exact ⟨scan_trace .., wide.executionCosts_two _ 0 1 rfl⟩

example : (oblivious (scan 0 1)).trace narrow () 3 = (oblivious (scan 0 1)).trace wide () 3 :=
  trace_oblivious _ _ _ _ _

-- A block-size knob can change the order. Swapping the addresses does not change these
-- particular miss counts; this is not required for it to be a cache-aware algorithm.
private def tuned (C : Config) : TracedRAM Unit ℕ :=
  if C.lineWords = 1 then scan 0 1 else scan 1 0

example : (aware tuned).trace narrow () 3 = some [[], [0], [1]] ∧
    (aware tuned).trace wide () 3 = some [[], [1], [0]] := by
  constructor
  · rw [trace_aware, show tuned narrow = scan 0 1 from rfl]
    exact scan_trace ..
  · rw [trace_aware, show tuned wide = scan 1 0 from rfl]
    exact scan_trace ..

private def quadratic (n : ℕ) : Config :=
  ⟨(n + 1)^2, n + 1, by omega, by nlinarith⟩

private def linear (n : ℕ) : Config := ⟨n + 1, n + 1, by omega, le_rfl⟩

example : TallCache atTop quadratic := by
  refine (tallCache_iff ..).2 ⟨1, zero_lt_one, Eventually.of_forall fun i => ?_⟩
  change 1 * ((i + 1 : ℕ) : ℝ)^2 ≤ (((i + 1)^2 : ℕ) : ℝ)
  rw [Nat.cast_pow, one_mul]

example : ¬ TallCache atTop linear := by
  intro h
  obtain ⟨c, hc, hbound⟩ := (tallCache_iff ..).1 h
  obtain ⟨N, hN⟩ := eventually_atTop.mp hbound
  obtain ⟨m, hm⟩ := exists_nat_gt c⁻¹
  let n := max m N
  have hcn : 1 < c * ((n + 1 : ℕ) : ℝ) := by
    have hmn : (m : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (show m ≤ n + 1 by omega)
    calc
      1 = c * c⁻¹ := (mul_inv_cancel₀ hc.ne').symm
      _ < c * ((n + 1 : ℕ) : ℝ) := mul_lt_mul_of_pos_left (hm.trans_le hmn) hc
  have hn : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
  have hb := hN n (le_max_right ..)
  change c * ((n + 1 : ℕ) : ℝ)^2 ≤ ((n + 1 : ℕ) : ℝ) at hb
  nlinarith [mul_pos (sub_pos.mpr hcn) hn]

end Cslib.Algorithms.Lean.IdealCache.Tests
