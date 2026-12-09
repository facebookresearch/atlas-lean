/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Epidemiology.PoissonCusum

/-! # Checks for Poisson CUSUM with a likelihood-ratio reference value -/

open MeasureTheory ProbabilityTheory Domains.Biology.Epidemiology.PoissonCusum
open scoped NNReal

namespace DomainsTest.Biology.PoissonCusum

-- Poisson means `μ₀ = 1 < 2 = μ₁`, threshold `h = 1`, forgetting factor `γ = 1 / 2`.

/-- The log-ratio `a` at means `1 < 2`. -/
private noncomputable def a0 : ℝ := Real.log (((2 : ℝ≥0) : ℝ) / ((1 : ℝ≥0) : ℝ))

/-- The reference value `k` at means `1 < 2`. -/
private noncomputable def k0 : ℝ :=
  (((2 : ℝ≥0) : ℝ) - ((1 : ℝ≥0) : ℝ)) /
    (Real.log ((2 : ℝ≥0) : ℝ) - Real.log ((1 : ℝ≥0) : ℝ))

private theorem a0_eq : a0 = Real.log 2 := by
  unfold a0
  congr 1
  norm_num

private theorem k0_bounds : (1 : ℝ) < k0 ∧ k0 < 2 := by
  obtain ⟨ha, hk0, hk1, hlog, hex, hcc, hct, hew, hec, het⟩ :=
    poissonCusum_likelihoodRatio (1 : ℝ≥0) 2 (by norm_num) (by norm_num) (1 : ℝ)
      (1 / 2) (by norm_num) (by norm_num) (by norm_num)
  have c2 : ((2 : ℝ≥0) : ℝ) = 2 := by norm_num
  have c1 : ((1 : ℝ≥0) : ℝ) = 1 := by norm_num
  unfold k0
  simpa only [c1, c2] using ⟨hk0, hk1⟩

example : 0 < Real.log 2 := by
  obtain ⟨ha, hk0, hk1, hlog, hex, hcc, hct, hew, hec, het⟩ :=
    poissonCusum_likelihoodRatio (1 : ℝ≥0) 2 (by norm_num) (by norm_num) (1 : ℝ)
      (1 / 2) (by norm_num) (by norm_num) (by norm_num)
  have h21 : ((2 : ℝ≥0) : ℝ) / ((1 : ℝ≥0) : ℝ) = 2 := by norm_num
  simpa [h21] using ha

example : Real.log ((poissonMeasure 2).real {2} / (poissonMeasure 1).real {2}) =
    2 * Real.log 2 - 1 := by
  obtain ⟨ha, hk0, hk1, hlog, hex, hcc, hct, hew, hec, het⟩ :=
    poissonCusum_likelihoodRatio (1 : ℝ≥0) 2 (by norm_num) (by norm_num) (1 : ℝ)
      (1 / 2) (by norm_num) (by norm_num) (by norm_num)
  have h2 := hlog 2
  have h21 : ((2 : ℝ≥0) : ℝ) / ((1 : ℝ≥0) : ℝ) = 2 := by norm_num
  have hd : ((2 : ℝ≥0) : ℝ) - ((1 : ℝ≥0) : ℝ) = 1 := by norm_num
  simpa only [h21, hd, Nat.cast_ofNat] using h2

example : llr (poissonMeasure 2) (poissonMeasure 1) 2 = 2 * Real.log 2 - 1 := by
  obtain ⟨ha, hk0, hk1, hlog, hex, hcc, hct, hew, hec, het⟩ :=
    poissonCusum_likelihoodRatio (1 : ℝ≥0) 2 (by norm_num) (by norm_num) (1 : ℝ)
      (1 / 2) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨h10, h01, hllr, hpage, hhit⟩ := hex
  rw [hllr 2]
  have h2 := hlog 2
  have h21 : ((2 : ℝ≥0) : ℝ) / ((1 : ℝ≥0) : ℝ) = 2 := by norm_num
  have hd : ((2 : ℝ≥0) : ℝ) - ((1 : ℝ≥0) : ℝ) = 1 := by norm_num
  simpa only [h21, hd, Nat.cast_ofNat] using h2

private theorem count_C1 : countCusum k0 1 (fun _ => 5) = 5 - k0 := by
  have hk2 : k0 < 2 := k0_bounds.2
  have c5 : ((5 : ℕ) : ℝ) = (5 : ℝ) := by norm_num
  have h5k : (0 : ℝ) ≤ 0 + ((5 : ℕ) : ℝ) - k0 := by
    rw [c5]
    linarith
  simp only [countCusum]
  rw [max_eq_right h5k, c5]
  ring

private theorem count_alarm_one :
    hittingAfter (countCusum k0) (Set.Ioi 1) 1 (fun _ => 5) = 1 := by
  obtain ⟨ha, hk0, hk1, hlog, hex, hcc, hct, hew, hec, het⟩ :=
    poissonCusum_likelihoodRatio (1 : ℝ≥0) 2 (by norm_num) (by norm_num) (1 : ℝ)
      (1 / 2) (by norm_num) (by norm_num) (by norm_num)
  refine (hcc (fun _ => 5) 1).mpr ⟨by norm_num, ?_, ?_⟩
  · change (1 : ℝ) < countCusum k0 1 (fun _ => 5)
    rw [count_C1]
    have hk2 : k0 < 2 := k0_bounds.2
    linarith
  · intro j hj1 hjlt
    exact absurd hjlt (not_lt_of_ge hj1)

example : hittingAfter (countCusum k0) (Set.Ioi 1) 1 (fun _ => 1) = ⊤ := by
  obtain ⟨ha, hk0, hk1, hlog, hex, hcc, hct, hew, hec, het⟩ :=
    poissonCusum_likelihoodRatio (1 : ℝ≥0) 2 (by norm_num) (by norm_num) (1 : ℝ)
      (1 / 2) (by norm_num) (by norm_num) (by norm_num)
  apply (hct (fun _ => 1)).mpr
  intro n hn1
  have hz : ∀ n, countCusum k0 n (fun _ => 1) = 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      have hk1' : (1 : ℝ) < k0 := k0_bounds.1
      simp only [countCusum, ih]
      rw [max_eq_left]
      simp only [Nat.cast_one]
      linarith
  change countCusum k0 n (fun _ => 1) ≤ 1
  rw [hz n]
  norm_num

private theorem ewma_two : ewma (1 / 2) 2 (fun _ => 2) = 3 / 2 := by
  obtain ⟨ha, hk0, hk1, hlog, hex, hcc, hct, hew, hec, het⟩ :=
    poissonCusum_likelihoodRatio (1 : ℝ≥0) 2 (by norm_num) (by norm_num) (1 : ℝ)
      (1 / 2) (by norm_num) (by norm_num) (by norm_num)
  have h2 := hew (fun _ => 2) 2
  rw [h2]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

private theorem ewma_one : ewma (1 / 2) 1 (fun _ => 2) = 1 := by
  simp only [ewma]
  norm_num

example : hittingAfter (ewma (1 / 2)) (Set.Ioi 1) 1 (fun _ => 2) = 2 := by
  obtain ⟨ha, hk0, hk1, hlog, hex, hcc, hct, hew, hec, het⟩ :=
    poissonCusum_likelihoodRatio (1 : ℝ≥0) 2 (by norm_num) (by norm_num) (1 : ℝ)
      (1 / 2) (by norm_num) (by norm_num) (by norm_num)
  refine (hec (fun _ => 2) 2).mpr ⟨by norm_num, ?_, ?_⟩
  · rw [ewma_two]
    norm_num
  · intro j hj1 hjlt
    have hj : j = 1 := by omega
    subst hj
    rw [ewma_one]

example : hittingAfter (ewma (1 / 2)) (Set.Ioi 1) 1 (fun _ => 1) = ⊤ := by
  obtain ⟨ha, hk0, hk1, hlog, hex, hcc, hct, hew, hec, het⟩ :=
    poissonCusum_likelihoodRatio (1 : ℝ≥0) 2 (by norm_num) (by norm_num) (1 : ℝ)
      (1 / 2) (by norm_num) (by norm_num) (by norm_num)
  apply (het (fun _ => 1)).mpr
  intro n hn1
  have hall : ∀ n, ewma (1 / 2) n (fun _ => 1) ≤ 1 := by
    intro n
    induction n with
    | zero => simp [ewma]
    | succ n ih =>
      simp only [ewma, Nat.cast_one]
      linarith
  exact hall n

example (h10 : poissonMeasure 2 ≪ poissonMeasure 1)
    (h01 : poissonMeasure 1 ≪ poissonMeasure 2) :
    hittingAfter (pageCusum (poissonMeasure 1) (poissonMeasure 2) h10 h01)
      (Set.Ioi (a0 * 1)) 1 (fun _ => 5) = 1 := by
  obtain ⟨ha, hk0, hk1, hlog, hex, hcc, hct, hew, hec, het⟩ :=
    poissonCusum_likelihoodRatio (1 : ℝ≥0) 2 (by norm_num) (by norm_num) (1 : ℝ)
      (1 / 2) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨w10, w01, hllr, hpage, hhit⟩ := hex
  have hhit5 : hittingAfter (pageCusum (poissonMeasure 1) (poissonMeasure 2) h10 h01)
      (Set.Ioi (a0 * 1)) 1 (fun _ => 5) =
      hittingAfter (countCusum k0) (Set.Ioi 1) 1 (fun _ => 5) :=
    hhit (fun _ => 5)
  rw [hhit5]
  exact count_alarm_one

example (h10 : poissonMeasure 2 ≪ poissonMeasure 1)
    (h01 : poissonMeasure 1 ≪ poissonMeasure 2) :
    pageCusum (poissonMeasure 1) (poissonMeasure 2) h10 h01 1 (fun _ => 5) =
      Real.log 2 * (5 - k0) := by
  obtain ⟨ha, hk0, hk1, hlog, hex, hcc, hct, hew, hec, het⟩ :=
    poissonCusum_likelihoodRatio (1 : ℝ≥0) 2 (by norm_num) (by norm_num) (1 : ℝ)
      (1 / 2) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨w10, w01, hllr, hpage, hhit⟩ := hex
  have h1 : pageCusum (poissonMeasure 1) (poissonMeasure 2) h10 h01 1 (fun _ => 5) =
      a0 * countCusum k0 1 (fun _ => 5) :=
    hpage (fun _ => 5) 1
  rw [a0_eq, count_C1] at h1
  exact h1

end DomainsTest.Biology.PoissonCusum
