/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.TwoPopulationWrightFisher
import Mathlib.Tactic.NormNum

/-!
# Tests for two-population neutral Wright–Fisher drift

The examples start two populations with one derived copy out of two each, give them different
size histories, and check the total mass, one step of the recursion of expected frequencies, and
the equality of expected frequencies after seven generations. Starting from different expected
frequencies, the expected frequencies stay different: the equal start is needed.
-/

open Finset Domains.Biology.PopulationGenetics.TwoPopulationWrightFisher

namespace DomainsTest.Biology.PopulationGenetics.TwoPopulationWrightFisher

/-- Population `X` has `t + 2` gene copies in generation `t`. -/
private abbrev sizeX : ℕ → ℕ := fun t ↦ t + 2

/-- Population `Y` keeps `2` gene copies. -/
private abbrev sizeY : ℕ → ℕ := fun _ ↦ 2

/-- At the split, one of the two gene copies of each population carries the derived allele. -/
private def half : Fin (sizeX 0 + 1) × Fin (sizeY 0 + 1) → ℝ := fun q ↦
  if q = (1, 1) then 1 else 0

/-- At the split, both gene copies of `X` and none of `Y` carry the derived allele. -/
private def apart : Fin (sizeX 0 + 1) × Fin (sizeY 0 + 1) → ℝ := fun q ↦
  if q = (2, 0) then 1 else 0

private theorem sum_half : ∑ q, half q = 1 := by
  simp [half]

private theorem mean_half_fst : ∑ q, half q * (q.1 / sizeX 0) = 1 / 2 := by
  simp [half, ite_mul]

private theorem mean_half_snd : ∑ q, half q * (q.2 / sizeY 0) = 1 / 2 := by
  simp [half, ite_mul]

private theorem sum_apart : ∑ q, apart q = 1 := by
  simp [apart]

/-- Every generation keeps total mass `1`. -/
example (t : ℕ) : ∑ q, law sizeX sizeY (fun _ ↦ 1 / 10) (fun _ ↦ 0) (1 / 100) 0 half t q = 1 :=
  sum_law sum_half t

/-- One generation with migration fraction `1/10` into `X` and mutation probability `1/100`:
the expected frequency in `X` becomes `1/100 + (99/100) (9/10 · 1/2 + 1/10 · 1/2) = 101/200`. -/
example : ∑ q, law sizeX sizeY (fun _ ↦ 1 / 10) (fun _ ↦ 0) (1 / 100) 0 half (0 + 1) q *
    (q.1 / sizeX (0 + 1)) = 101 / 200 := by
  rw [(sum_law_succ_mul_freq sum_half 0).1 (by simp)]
  simp only [law]
  rw [mean_half_fst, mean_half_snd]
  norm_num

/-- Non-vacuity: with equal expected frequencies at the split, the expected frequencies agree
after seven generations, although `X` grows and `Y` stays at two gene copies. -/
example : ∑ q, law sizeX sizeY (fun _ ↦ 1 / 10) (fun _ ↦ 0) (1 / 100) 0 half 7 q *
      (q.1 / sizeX 7) =
    ∑ q, law sizeX sizeY (fun _ ↦ 1 / 10) (fun _ ↦ 0) (1 / 100) 0 half 7 q *
      (q.2 / sizeY 7) :=
  sum_law_mul_freq_eq sum_half (mean_half_fst.trans mean_half_snd.symm)
    (fun _ ↦ by simp) (fun _ ↦ by simp) 7

/-- Without the equal start the conclusion fails: from frequencies `1` in `X` and `0` in `Y`,
with no mutation and no migration, the expected frequencies after one generation are still `1`
and `0`. -/
example :
    ∑ q, law sizeX sizeY (fun _ ↦ 0) (fun _ ↦ 0) 0 0 apart (0 + 1) q * (q.1 / sizeX (0 + 1)) =
        1 ∧
      ∑ q, law sizeX sizeY (fun _ ↦ 0) (fun _ ↦ 0) 0 0 apart (0 + 1) q *
        (q.2 / sizeY (0 + 1)) = 0 := by
  obtain ⟨hX, hY⟩ := sum_law_succ_mul_freq (mX := fun _ ↦ 0) (mY := fun _ ↦ 0) (u := 0) (v := 0)
    sum_apart 0
  refine ⟨?_, ?_⟩
  · rw [hX (by simp)]
    simp only [law]
    simp [apart, ite_mul]
  · rw [hY (by simp)]
    simp only [law]
    simp [apart, ite_mul]

end DomainsTest.Biology.PopulationGenetics.TwoPopulationWrightFisher
