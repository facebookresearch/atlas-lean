/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.SequentialRegionalVaccination

/-! Tests for the regional vaccination campaign model: the two schedules, the coverage and the
infection streams at explicit times for `K = 3` regions with capacity `v = 1 / 4` and campaign
length `T = 3` (target coverage `v T = 3 / 4`, switching times `t_k = k`), the sequential
schedule with one region, and non-vacuity witnesses for `campaignInfections_sequential_uniform`
with `K = 3` and `K = 2`. -/

open Filter Finset Topology

namespace DomainsTest.Biology.Epidemiology.SequentialRegionalVaccination

open Domains.Biology.Epidemiology.SequentialRegionalVaccination

/-- Under the uniform schedule with `v = 1 / 4` and `T = 3`, a region is vaccinated at rate `1 / 4`
at time `1` and not at all at times `4` and `-1`. -/
example : uniformRate (1 / 4) 3 2 1 = 1 / 4 ∧ uniformRate (1 / 4) 3 2 4 = 0 ∧
    uniformRate (1 / 4) 3 2 (-1) = 0 := by
  norm_num [uniformRate, Set.indicator_apply]

/-- Under the sequential schedule with `K = 3`, `v = 1 / 4` and `T = 3`, region `2` is vaccinated
at rate `K v = 3 / 4` at time `3 / 2` and not at all at times `1 / 2` and `5 / 2`, and regions `1`
and `2` are both vaccinated at the switching instant `t = 1`. -/
example : sequentialRate 3 (1 / 4) 3 2 (3 / 2) = 3 / 4 ∧ sequentialRate 3 (1 / 4) 3 2 (1 / 2) = 0 ∧
    sequentialRate 3 (1 / 4) 3 2 (5 / 2) = 0 ∧ sequentialRate 3 (1 / 4) 3 1 1 = 3 / 4 ∧
    sequentialRate 3 (1 / 4) 3 2 1 = 3 / 4 := by
  norm_num [sequentialRate, Set.indicator_apply]

/-- With a single region (`K = 1`), the sequential schedule of region `1` is the uniform one. -/
example (v T : ℝ) : sequentialRate 1 v T 1 = uniformRate v T 1 := by
  funext t
  simp [sequentialRate, uniformRate]

/-- Under the uniform schedule with `v = 1 / 4` and `T = 3`, a region's coverage is `1 / 2` at time
`2` and the target `3 / 4` at time `5`. -/
example : coverage (uniformRate (1 / 4) 3) 2 2 = 1 / 2 ∧
    coverage (uniformRate (1 / 4) 3) 2 5 = 3 / 4 := by
  rw [coverage_uniformRate (by norm_num), coverage_uniformRate (by norm_num)]
  norm_num

/-- Under the sequential schedule with `K = 3`, `v = 1 / 4` and `T = 3`, region `2` has coverage
`0` at time `1 / 2`, `3 / 8` at time `3 / 2` and the target `3 / 4` at times `2` and `3`. -/
example : coverage (sequentialRate 3 (1 / 4) 3) 2 (1 / 2) = 0 ∧
    coverage (sequentialRate 3 (1 / 4) 3) 2 (3 / 2) = 3 / 8 ∧
    coverage (sequentialRate 3 (1 / 4) 3) 2 2 = 3 / 4 ∧
    coverage (sequentialRate 3 (1 / 4) 3) 2 3 = 3 / 4 := by
  simp only [coverage_sequentialRate (by norm_num : (0 : ℝ) ≤ 3) (by norm_num : 1 ≤ 2)]
  norm_num

/-- Under the sequential schedule with `K = 3`, `v = 1 / 4`, `T = 3` and target `3 / 4`, region `2`
is infected at rate `h = 1 / 10` at time `3 / 2` and not at time `2`, while region `3` is still
infected at time `5 / 2`. -/
example : infectionStream (1 / 10) (3 / 4) (sequentialRate 3 (1 / 4) 3) 2 (3 / 2) = 1 / 10 ∧
    infectionStream (1 / 10) (3 / 4) (sequentialRate 3 (1 / 4) 3) 2 2 = 0 ∧
    infectionStream (1 / 10) (3 / 4) (sequentialRate 3 (1 / 4) 3) 3 (5 / 2) = 1 / 10 := by
  rw [show (3 / 4 : ℝ) = 1 / 4 * 3 by norm_num]
  simp only [infectionStream_sequentialRate (by norm_num : 0 < 3) (by norm_num : (0 : ℝ) < 1 / 4)
    (by norm_num : (0 : ℝ) < 3) _ (by norm_num : 1 ≤ 2),
    infectionStream_sequentialRate (by norm_num : 0 < 3) (by norm_num : (0 : ℝ) < 1 / 4)
    (by norm_num : (0 : ℝ) < 3) _ (by norm_num : 1 ≤ 3)]
  norm_num

/-- Under the uniform schedule with `v = 1 / 4`, `T = 3` and target `3 / 4`, a region is infected
at rate `h = 1 / 10` at time `2` and not at time `3`. -/
example : infectionStream (1 / 10) (3 / 4) (uniformRate (1 / 4) 3) 1 2 = 1 / 10 ∧
    infectionStream (1 / 10) (3 / 4) (uniformRate (1 / 4) 3) 1 3 = 0 := by
  rw [show (3 / 4 : ℝ) = 1 / 4 * 3 by norm_num]
  simp only [infectionStream_uniformRate (by norm_num : (0 : ℝ) < 1 / 4)
    (by norm_num : (0 : ℝ) < 3)]
  norm_num

/-- **Non-vacuity witness with `K = 3`.** With `K = 3` regions, capacity `v = 1 / 4`, campaign
length `T = 3`, target coverage `p = 3 / 4` and infection rate `h = 1 / 10`, the hypotheses of
`campaignInfections_sequential_uniform` hold; region `2` first reaches the target at time `2`
under the sequential schedule, both campaigns end at time `3`, and the campaign infections are
`3 / 10` under the uniform schedule and `1 / 5 = (2 / 3) (3 / 10)` under the sequential one. -/
example : IsLeast {t | 3 / 4 ≤ coverage (sequentialRate 3 (1 / 4) 3) 2 t} 2 ∧
    IsLeast {t | ∀ k ∈ Icc 1 3, 3 / 4 ≤ coverage (uniformRate (1 / 4) 3) k t} 3 ∧
    IsLeast {t | ∀ k ∈ Icc 1 3, 3 / 4 ≤ coverage (sequentialRate 3 (1 / 4) 3) k t} 3 ∧
    campaignInfections 3 3 (1 / 10) (3 / 4) (uniformRate (1 / 4) 3) = 3 / 10 ∧
    campaignInfections 3 3 (1 / 10) (3 / 4) (sequentialRate 3 (1 / 4) 3) = 1 / 5 := by
  obtain ⟨-, -, -, hseq, hendu, hends, huni, -, -, hfrac, -, -⟩ :=
    campaignInfections_sequential_uniform (K := 3) (v := 1 / 4) (T := 3) (h := 1 / 10)
      (p := 3 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := hseq 2 (by simp)
  norm_num at h2
  refine ⟨h2, hendu, hends, by rw [huni]; norm_num, ?_⟩
  rw [hfrac, huni]
  norm_num

/-- **Non-vacuity witness with `K = 2`.** With `K = 2` regions, `v = 1 / 2`, `T = 1`, target
coverage `p = 1 / 2` and `h = 1`, the sequential campaign has `3 / 4` of the uniform campaign's
infections, `(1 / 2) ∑_{k=1}^2 k / 2 = 3 / 4`, and the fraction `(K + 1) / (2 K)` is `1` for
`K = 1`, `3 / 4` for `K = 2`, and tends to `1 / 2`. -/
example : campaignInfections 2 1 1 (1 / 2) (sequentialRate 2 (1 / 2) 1) = 3 / 4 ∧
    campaignInfections 2 1 1 (1 / 2) (uniformRate (1 / 2) 1) = 1 ∧
    1 / (2 : ℝ) * ∑ k ∈ Icc (1 : ℕ) 2, (k : ℝ) / 2 = 3 / 4 ∧
    ((1 : ℕ) + 1 : ℝ) / (2 * (1 : ℕ)) = 1 ∧ ((2 : ℕ) + 1 : ℝ) / (2 * (2 : ℕ)) = 3 / 4 ∧
    Tendsto (fun n : ℕ => ((n : ℝ) + 1) / (2 * n)) atTop (𝓝 (1 / 2)) := by
  obtain ⟨-, -, -, -, -, -, huni, hseq, hclosed, -, -, hlim⟩ :=
    campaignInfections_sequential_uniform (K := 2) (v := 1 / 2) (T := 1) (h := 1) (p := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨?_, huni.trans (by norm_num), ?_, by norm_num, by norm_num, hlim⟩
  · rw [hseq, hclosed]
    norm_num
  · rw [show Icc 1 2 = {1, 2} from rfl, Finset.sum_pair (by norm_num)]
    norm_num

end DomainsTest.Biology.Epidemiology.SequentialRegionalVaccination
