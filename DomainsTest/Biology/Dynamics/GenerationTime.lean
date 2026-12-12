/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Dynamics.GenerationTime
import Mathlib.Order.Interval.Set.OrdConnected
import Mathlib.Tactic.NormNum

/-!
# Generation time tests

These tests use the growth law `N t = 3 * 2 ^ ((t - 1) / 2)` on the interval
`Set.Icc 0 10`, with reference time `1`, initial value `3` and generation time `2`.
They exercise the initial value, doubling over one generation time at `t = 3`, the discrete
law at `k = 2` generations, the logarithm identity and generation-time inversion at `t = 5`,
and the logarithm identity before the reference time at `t = 0`.

Sources: N. Parker, M. Schneegurt, A.-H. Thi Tu, P. Lister and B. M. Forster,
*Microbiology*, OpenStax (2016), Section 9.1, "Generation Time" and "The Log Phase",
https://openstax.org/books/microbiology/pages/9-1-how-microbes-grow.
-/

namespace DomainsTest.Biology.GenerationTime

open WantedExt.Biology.GenerationTimeWanted (exponential_growth_generation_time)
open Domains.Biology.Microbiology.MicrobialGrowth (HasExponentialGrowthWithGenerationTime)

example : (fun t : ℝ ↦ 3 * (2 : ℝ) ^ ((t - 1) / 2)) 1 = 3 := by
  have h := exponential_growth_generation_time (I := Set.Icc (0 : ℝ) 10)
    (N := fun t : ℝ ↦ 3 * (2 : ℝ) ^ ((t - 1) / 2)) (t₀ := 1) (N₀ := 3) (g := 2)
    Set.ordConnected_Icc
    ⟨0, Set.mem_Icc.mpr ⟨le_rfl, by norm_num⟩, 10,
      Set.mem_Icc.mpr ⟨by norm_num, le_rfl⟩, by norm_num⟩
    (Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩) (by norm_num) (by norm_num)
    (fun t _ ↦ rfl)
  exact h.1

example : (fun t : ℝ ↦ 3 * (2 : ℝ) ^ ((t - 1) / 2)) (3 + 2) =
    2 * (fun t : ℝ ↦ 3 * (2 : ℝ) ^ ((t - 1) / 2)) 3 := by
  have h := exponential_growth_generation_time (I := Set.Icc (0 : ℝ) 10)
    (N := fun t : ℝ ↦ 3 * (2 : ℝ) ^ ((t - 1) / 2)) (t₀ := 1) (N₀ := 3) (g := 2)
    Set.ordConnected_Icc
    ⟨0, Set.mem_Icc.mpr ⟨le_rfl, by norm_num⟩, 10,
      Set.mem_Icc.mpr ⟨by norm_num, le_rfl⟩, by norm_num⟩
    (Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩) (by norm_num) (by norm_num)
    (fun t _ ↦ rfl)
  exact h.2.1 3 (Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩)
    (Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩)

example : (fun t : ℝ ↦ 3 * (2 : ℝ) ^ ((t - 1) / 2)) (1 + ((2 : ℕ) : ℝ) * 2) =
    3 * (2 : ℝ) ^ (2 : ℕ) := by
  have h := exponential_growth_generation_time (I := Set.Icc (0 : ℝ) 10)
    (N := fun t : ℝ ↦ 3 * (2 : ℝ) ^ ((t - 1) / 2)) (t₀ := 1) (N₀ := 3) (g := 2)
    Set.ordConnected_Icc
    ⟨0, Set.mem_Icc.mpr ⟨le_rfl, by norm_num⟩, 10,
      Set.mem_Icc.mpr ⟨by norm_num, le_rfl⟩, by norm_num⟩
    (Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩) (by norm_num) (by norm_num)
    (fun t _ ↦ rfl)
  exact h.2.2.1 2 (Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩)

example : ∃ n : ℝ, n = 2 ∧
    n = Real.logb 2 (((fun t : ℝ ↦ 3 * (2 : ℝ) ^ ((t - 1) / 2)) 5) / 3) ∧
    (2 : ℝ) = (5 - 1) / n := by
  have h := exponential_growth_generation_time (I := Set.Icc (0 : ℝ) 10)
    (N := fun t : ℝ ↦ 3 * (2 : ℝ) ^ ((t - 1) / 2)) (t₀ := 1) (N₀ := 3) (g := 2)
    Set.ordConnected_Icc
    ⟨0, Set.mem_Icc.mpr ⟨le_rfl, by norm_num⟩, 10,
      Set.mem_Icc.mpr ⟨by norm_num, le_rfl⟩, by norm_num⟩
    (Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩) (by norm_num) (by norm_num)
    (fun t _ ↦ rfl)
  obtain ⟨n, hn, hlog, hgen⟩ := h.2.2.2 5 (Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩)
  have hn2 : n = 2 := by
    rw [hn]
    norm_num
  exact ⟨n, hn2, hlog, hgen (by norm_num)⟩

example : Real.logb 2 (((fun t : ℝ ↦ 3 * (2 : ℝ) ^ ((t - 1) / 2)) 0) / 3) = -1 / 2 := by
  have h := exponential_growth_generation_time (I := Set.Icc (0 : ℝ) 10)
    (N := fun t : ℝ ↦ 3 * (2 : ℝ) ^ ((t - 1) / 2)) (t₀ := 1) (N₀ := 3) (g := 2)
    Set.ordConnected_Icc
    ⟨0, Set.mem_Icc.mpr ⟨le_rfl, by norm_num⟩, 10,
      Set.mem_Icc.mpr ⟨by norm_num, le_rfl⟩, by norm_num⟩
    (Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩) (by norm_num) (by norm_num)
    (fun t _ ↦ rfl)
  obtain ⟨n, hn, hlog, -⟩ := h.2.2.2 0 (Set.mem_Icc.mpr ⟨le_rfl, by norm_num⟩)
  rw [← hlog, hn]
  norm_num

/-- The same growth law satisfies the definition, which packages the model's hypotheses. -/
example : HasExponentialGrowthWithGenerationTime (Set.Icc (0 : ℝ) 10)
    (fun t : ℝ ↦ 3 * (2 : ℝ) ^ ((t - 1) / 2)) 1 3 2 :=
  ⟨Set.ordConnected_Icc,
    ⟨0, Set.mem_Icc.mpr ⟨le_rfl, by norm_num⟩, 10,
      Set.mem_Icc.mpr ⟨by norm_num, le_rfl⟩, by norm_num⟩,
    Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num, fun t _ ↦ rfl⟩

/-- The definition feeds the consequences: the population doubles over one generation time. -/
example : (fun t : ℝ ↦ 3 * (2 : ℝ) ^ ((t - 1) / 2)) (3 + 2) =
    2 * (fun t : ℝ ↦ 3 * (2 : ℝ) ^ ((t - 1) / 2)) 3 := by
  obtain ⟨hI, hnd, ht₀, hN₀, hg, hgrowth⟩ :
      HasExponentialGrowthWithGenerationTime (Set.Icc (0 : ℝ) 10)
        (fun t : ℝ ↦ 3 * (2 : ℝ) ^ ((t - 1) / 2)) 1 3 2 :=
    ⟨Set.ordConnected_Icc,
      ⟨0, Set.mem_Icc.mpr ⟨le_rfl, by norm_num⟩, 10,
        Set.mem_Icc.mpr ⟨by norm_num, le_rfl⟩, by norm_num⟩,
      Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num, fun t _ ↦ rfl⟩
  exact (exponential_growth_generation_time _ _ _ _ _ hI hnd ht₀ hN₀ hg hgrowth).2.1 3
    (Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩)
    (Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩)

/-- A positive generation time is part of the definition: `g = 0` is not an instance. -/
example : ¬ HasExponentialGrowthWithGenerationTime (Set.Icc (0 : ℝ) 10)
    (fun t : ℝ ↦ 3 * (2 : ℝ) ^ ((t - 1) / 2)) 1 3 0 := by
  rintro ⟨-, -, -, -, hg, -⟩
  exact absurd hg (by norm_num)

end DomainsTest.Biology.GenerationTime
