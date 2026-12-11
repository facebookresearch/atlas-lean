/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.CriticalDomainSize

/-!
# Tests for critical domain size and unstable Neumann mode count

The band `(1, 9)` has no unstable modes on a small domain, excludes both endpoint modes,
and contains three modes on a domain of length `2π`. The theorem also gives count bounds,
a positive-count guarantee, and asymptotic slope `2 / π`.
-/

namespace DomainsTest.Biology.CriticalDomainSize

open WantedExt.Biology.CriticalDomainSizeWanted
open MathlibExt.Biology.Dynamics.TuringPatterns

example : unstableNeumannModeCount 1 3 (Real.pi / 4) = 0 := by
  apply (critical_domain_size_neumann_mode_count (kminus := 1) (kplus := 3)
    (by norm_num) (by norm_num)).1 _ (by positivity)
  have hpi := Real.pi_pos
  linarith

example : unstableNeumannModeCount 1 3 Real.pi = 1 := by
  have hset : {n : ℕ | 1 ≤ n ∧ (1 : ℝ) ^ 2 < (neumannWavenumber Real.pi n) ^ 2 ∧
      (neumannWavenumber Real.pi n) ^ 2 < (3 : ℝ) ^ 2} = {2} := by
    ext n
    have hw : neumannWavenumber Real.pi n = n := by
      simp [neumannWavenumber, Real.pi_ne_zero]
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, hw,
      sq_lt_sq₀ (by norm_num : (0 : ℝ) ≤ 1) hn,
      sq_lt_sq₀ hn (by norm_num : (0 : ℝ) ≤ 3)]
    norm_cast
    omega
  unfold unstableNeumannModeCount
  rw [hset]
  simp

example : unstableNeumannModeCount 1 3 (2 * Real.pi) = 3 := by
  have hset : {n : ℕ | 1 ≤ n ∧ (1 : ℝ) ^ 2 < (neumannWavenumber (2 * Real.pi) n) ^ 2 ∧
      (neumannWavenumber (2 * Real.pi) n) ^ 2 < (3 : ℝ) ^ 2} = {3, 4, 5} := by
    ext n
    have hw : neumannWavenumber (2 * Real.pi) n = (n : ℝ) / 2 := by
      unfold neumannWavenumber
      field_simp
    have hn : 0 ≤ (n : ℝ) / 2 := by positivity
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, hw,
      sq_lt_sq₀ (by norm_num : (0 : ℝ) ≤ 1) hn,
      sq_lt_sq₀ hn (by norm_num : (0 : ℝ) ≤ 3),
      lt_div_iff₀ (by norm_num : (0 : ℝ) < 2),
      div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)]
    norm_num
    omega
  unfold unstableNeumannModeCount
  rw [hset]
  norm_num

example : 3 ≤ (unstableNeumannModeCount 1 3 (2 * Real.pi) : ℝ) ∧
    (unstableNeumannModeCount 1 3 (2 * Real.pi) : ℝ) ≤ 5 := by
  have h := (critical_domain_size_neumann_mode_count (kminus := 1) (kplus := 3)
    (by norm_num) (by norm_num)).2.1 (2 * Real.pi) (by positivity)
  have hwidth : (3 - 1 : ℝ) / Real.pi * (2 * Real.pi) = 4 := by
    field_simp
    ring
  rw [hwidth] at h
  constructor <;> linarith [h.1, h.2]

example : 1 ≤ unstableNeumannModeCount 1 3 Real.pi := by
  apply (critical_domain_size_neumann_mode_count (kminus := 1) (kplus := 3)
    (by norm_num) (by norm_num)).2.2.1
  have hpi := Real.pi_pos
  norm_num
  linarith

example : Filter.Tendsto (fun L : ℝ => (unstableNeumannModeCount 1 3 L : ℝ) / L)
    Filter.atTop (nhds (2 / Real.pi)) := by
  convert (critical_domain_size_neumann_mode_count (kminus := 1) (kplus := 3)
    (by norm_num) (by norm_num)).2.2.2 using 1
  norm_num

end DomainsTest.Biology.CriticalDomainSize
