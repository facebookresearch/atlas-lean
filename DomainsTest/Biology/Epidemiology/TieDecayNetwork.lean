/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.TieDecayNetwork

/-!
# Tests for tie-decay networks

Two nodes with no initial tie interact once, at time `1`, with decay coefficient `1`. Their tie
is `0` up to time `1`, jumps by `1` there and is `exp (-2)` at time `3`; the network's ties and
snapshots are symmetric with zero diagonal.

Source: Q. Chen and M. A. Porter, *Epidemic thresholds of infectious diseases on tie-decay
networks*, arXiv:2009.12932 (2020), Section 2.
-/

namespace DomainsTest.Biology.Epidemiology.TieDecayNetwork

open Domains.Biology.Epidemiology Set

/-- Two nodes with no initial tie that interact once, at time `1`; the decay coefficient is `1`. -/
noncomputable def pair : TieDecayNetwork 2 where
  decay := 1
  decay_pos := one_pos
  initial := 0
  initial_isSymm := Matrix.isSymm_zero
  initial_self _ := rfl
  times i j := if i = j then ∅ else {1}
  times_symm i j := by
    by_cases h : i = j
    · simp [h]
    · simp [h, Ne.symm h]
  times_self i := by simp
  times_pos i j s hs := by
    split_ifs at hs with h
    · simp at hs
    · rw [mem_singleton_iff] at hs
      rw [hs]
      exact one_pos
  times_finite i j t := by
    split_ifs
    · simp
    · exact (finite_singleton 1).inter_of_left _

example : pair.strength 0 = 0 := pair.strength_zero

example (t : ℝ) : (pair.strength t).IsSymm := pair.strength_isSymm t

example (t : ℝ) : pair.strength t 1 1 = 0 := pair.strength_self t 1

/-- Up to and including the interaction time, the tie is still `0`. -/
theorem strength_one : pair.strength 1 0 1 = 0 := by
  simp [TieDecayNetwork.strength, pair]

/-- The interaction at time `1` adds `1`, which decays to `exp (-2)` by time `3`. -/
example : pair.strength 3 0 1 = Real.exp (-2) := by
  have hs : pair.times 0 1 ∩ Ico 1 (1 + 2) = {1} := by
    ext s
    simp only [pair, mem_inter_iff, mem_Ico, mem_singleton_iff]
    norm_num
    intro h
    norm_num [h]
  have h := pair.strength_add_of_inter_eq_singleton (by norm_num : (0 : ℝ) < 2) hs
  rw [strength_one, show (1 : ℝ) + 2 = 3 by norm_num] at h
  rw [h]
  show Real.exp (-1 * 2) * (0 + 1) = Real.exp (-2)
  norm_num

example (Δt : ℝ) (τ : ℕ) : (pair.snapshot Δt τ).IsSymm := pair.snapshot_isSymm Δt τ

example (Δt : ℝ) (τ : ℕ) : pair.snapshot Δt τ 0 0 = 0 := pair.snapshot_self Δt τ 0

end DomainsTest.Biology.Epidemiology.TieDecayNetwork
