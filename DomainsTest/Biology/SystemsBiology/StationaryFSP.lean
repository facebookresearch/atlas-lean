/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.SystemsBiology.StationaryFSP
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Singleton and two-state projections -/

open StationaryFSP.FactorialBirthDeath Finset

-- The singleton reset is a self-jump: its generator is zero but its outflow is nonzero.
example : projectedMass 0 0 = 1 ∧ originFactor 0 = 1 / 2 := by
  have h := (projected_stationary 0).2.2.1
  simp only [sum_range_succ, sum_range_zero, zero_add] at h
  exact ⟨h, by norm_num [originFactor, h, birthRate]⟩

-- With two states the outward birth and the ordinary death both return to zero.
example : projectedMass 1 0 = 9 / 11 ∧ projectedMass 1 1 = 2 / 11 ∧
    originFactor 1 = 1 / 22 := by
  obtain ⟨_, _, ht, hs⟩ := projected_stationary 1
  have h := hs (fun k ↦ if k = 1 then 1 else 0)
  norm_num [sum_range_succ, birthRate] at ht h
  have h₀ : projectedMass 1 0 = 9 / 11 := by linarith
  have h₁ : projectedMass 1 1 = 2 / 11 := by linarith
  exact ⟨h₀, h₁, by norm_num [originFactor, h₁, birthRate]⟩
