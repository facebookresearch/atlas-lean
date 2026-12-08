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

open CacheAlgorithm Cslib.Decidability Filter

private def narrow : Config := ⟨2, 1, by decide, by decide⟩
private def wide : Config := ⟨2, 2, by decide, by decide⟩

-- Three steps: one immediate load and two reads. Input words start in memory.
private def scan (a b : ℕ) : List RAMInstr := [.load (.imm 0), .load (.dir a), .load (.dir b)]

private def scanSteps (a b : ℕ) : List RAMStepAccesses :=
  [⟨[], by decide⟩, ⟨[a], by simp⟩, ⟨[b], by simp⟩]

private theorem scan_trace (C : Config) (input : List ℕ) (a b : ℕ) :
    (oblivious (scan a b)).trace C input 3 = some (scanSteps a b) := by
  exact trace_oblivious_loads [none, some a, some b] C input 3

example : (oblivious (scan 0 1)).trace narrow [10, 20] 2 = none :=
  trace_oblivious_loads [none, some 0, some 1] narrow [10, 20] 2

-- Three memory accesses cannot be packaged as one step, even as an input to the cost function.
example : ¬ ∃ step : RAMStepAccesses, step.words = [0, 1, 2] := by
  rintro ⟨s, hs⟩
  have h := s.length_le_two
  rw [hs] at h
  contradiction

-- Indirection reads word 2, whose payload value is 7, then writes word 7.
example : (oblivious [.store (.ind 2)]).trace narrow [90, 7] 1 =
    some [⟨[2, 7], by decide⟩] :=
  trace_oblivious_indirect_store narrow [90, 7] 2

-- The payloads agree after zero padding, but word 0 contains 1 versus 2. One indirect store
-- therefore reads the same length word and writes different targets, in a single counted step.
example : (oblivious [.store (.ind 0)]).trace narrow [1] 1 ≠
    (oblivious [.store (.ind 0)]).trace narrow [1, 0] 1 := by
  rw [trace_oblivious_indirect_store, trace_oblivious_indirect_store]
  intro h
  have hw := congrArg (Option.map (List.map RAMStepAccesses.words)) h
  exact (by decide : (some [[0, 1]] : Option (List (List ℕ))) ≠ some [[0, 2]]) hw

-- The length and first payload word fit into one wide line but occupy two narrow lines.
example : (oblivious (scan 0 1)).trace narrow [10, 20] 3 = some (scanSteps 0 1) ∧
    narrow.executionCosts (scanSteps 0 1) = (3, 2) := by
  exact ⟨scan_trace .., narrow.executionCosts_two _ 0 1 rfl⟩

example : (oblivious (scan 0 1)).trace wide [10, 20] 3 = some (scanSteps 0 1) ∧
    wide.executionCosts (scanSteps 0 1) = (3, 1) := by
  exact ⟨scan_trace .., wide.executionCosts_two _ 0 1 rfl⟩

example : (oblivious (scan 0 1)).trace narrow [10, 20] 3 =
    (oblivious (scan 0 1)).trace wide [10, 20] 3 :=
  trace_oblivious _ _ _ _ _

-- A line-size knob can change which word is read first, even on the same input words.
private def tuned (C : Config) : List RAMInstr :=
  if C.lineWords = 1 then scan 0 1 else scan 1 0

example : (aware tuned).trace narrow [10, 20] 3 = some (scanSteps 0 1) ∧
    (aware tuned).trace wide [10, 20] 3 = some (scanSteps 1 0) := by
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
