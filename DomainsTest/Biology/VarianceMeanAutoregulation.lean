/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.VarianceMeanAutoregulation
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Tests for variance-to-mean ratio and autoregulation of a single gene

Three finitely supported instances exercise the main theorem: a two-point law with
`VMR = 1 / 3` and nonincreasing relative growth rate (sub-Poisson case), a four-point law
with `VMR = 58 / 45` and non-monotone relative growth rate (super-Poisson case), and a
three-point law with `VMR = 1` where the relative growth rate rises and then falls (both
autoregulation signs at different levels). Two corollaries derive strict super- and
sub-Poisson conclusions from strict monotonicity somewhere.

Source: Y. Wang and S. He, "Inference on autoregulation in gene expression with
variance-to-mean ratio", Journal of Mathematical Biology (2023), single-gene
setup (Eq. (1)), Example 1, Lemma 1, Proposition 1 and the proof of Lemma 1,
https://doi.org/10.1007/s00285-023-01924-6, PMCID PMC10154285.
-/

@[expose] public section

namespace DomainsTest.Biology.VarianceMeanAutoregulation

open WantedExt.Biology.VarianceMeanAutoregulationWanted

/-- Birth rates for the two-point instance: `h 1 = 2`, `h n = 0` for `n ≥ 2`. -/
private noncomputable def fA : ℕ → ℝ := fun n => if n = 1 then 2 else 0

/-- Degradation rates for the two-point instance. -/
private noncomputable def gA : ℕ → ℝ := fun _ => 1

/-- Stationary law for the two-point instance: masses `1 / 3`, `2 / 3` at `0`, `1`. -/
private noncomputable def PA : ℕ → ℝ :=
  fun n => if n = 0 then 1 / 3 else if n = 1 then 2 / 3 else 0

private theorem outsideA2 (b : ℕ) (hb : b ∉ Finset.range 2) : PA b = 0 := by
  simp only [Finset.mem_range, not_lt] at hb
  have hb0 : b ≠ 0 := by omega
  have hb1 : b ≠ 1 := by omega
  simp [PA, hb0, hb1]

private theorem hA_sum : ∑' n, PA n = 1 := by
  have h : HasSum PA 1 := by
    have h2 : HasSum PA (∑ i ∈ Finset.range 2, PA i) :=
      hasSum_sum_of_ne_finset_zero (s := Finset.range 2) (fun b hb => outsideA2 b hb)
    rw [show (∑ i ∈ Finset.range 2, PA i) = 1 from by
      norm_num [Finset.sum_range_succ, PA]] at h2
    exact h2
  exact h.tsum_eq

private theorem hA_hasMean : HasSum (fun n : ℕ => (n : ℝ) * PA n) (2 / 3) := by
  have h2 : HasSum (fun n : ℕ => (n : ℝ) * PA n)
      (∑ i ∈ Finset.range 2, (i : ℝ) * PA i) :=
    hasSum_sum_of_ne_finset_zero (s := Finset.range 2) (fun b hb => by
      rw [outsideA2 b hb, mul_zero])
  rw [show (∑ i ∈ Finset.range 2, (i : ℝ) * PA i) = 2 / 3 from by
    norm_num [Finset.sum_range_succ, PA]] at h2
  exact h2

private theorem hA_mean : statMean PA = 2 / 3 := by
  simp only [statMean]
  exact hA_hasMean.tsum_eq

private theorem hA_Mean : Summable (fun n : ℕ => (n : ℝ) * PA n) :=
  hA_hasMean.summable

private theorem hA_hasSecond : HasSum (fun n : ℕ => (n : ℝ) ^ 2 * PA n) (2 / 3) := by
  have h2 : HasSum (fun n : ℕ => (n : ℝ) ^ 2 * PA n)
      (∑ i ∈ Finset.range 2, (i : ℝ) ^ 2 * PA i) :=
    hasSum_sum_of_ne_finset_zero (s := Finset.range 2) (fun b hb => by
      rw [outsideA2 b hb, mul_zero])
  rw [show (∑ i ∈ Finset.range 2, (i : ℝ) ^ 2 * PA i) = 2 / 3 from by
    norm_num [Finset.sum_range_succ, PA]] at h2
  exact h2

private theorem hA_Second : Summable (fun n : ℕ => (n : ℝ) ^ 2 * PA n) :=
  hA_hasSecond.summable

private theorem hA_var : statVariance PA = 2 / 9 := by
  have h : HasSum (fun n : ℕ => (((n : ℝ) - 2 / 3) ^ 2 * PA n)) (2 / 9) := by
    have h2 : HasSum (fun n : ℕ => (((n : ℝ) - 2 / 3) ^ 2 * PA n))
        (∑ i ∈ Finset.range 2, (((i : ℝ) - 2 / 3) ^ 2 * PA i)) :=
      hasSum_sum_of_ne_finset_zero (s := Finset.range 2) (fun b hb => by
        rw [outsideA2 b hb, mul_zero])
    rw [show (∑ i ∈ Finset.range 2, (((i : ℝ) - 2 / 3) ^ 2 * PA i)) = 2 / 9 from by
      norm_num [Finset.sum_range_succ, PA]] at h2
    exact h2
  simp only [statVariance, hA_mean]
  exact h.tsum_eq

private theorem hA_vmr : vmr PA = 1 / 3 := by
  simp only [vmr, hA_mean, hA_var]
  norm_num

private theorem hA_nonneg : ∀ n, 0 ≤ PA n := by
  intro n
  by_cases hn0 : n = 0
  · subst hn0
    norm_num [PA]
  · by_cases hn1 : n = 1
    · subst hn1
      norm_num [PA]
    · simp [PA, hn0, hn1]

private theorem hA_bal : ∀ n, PA (n + 1)
    = PA n * relGrowth fA gA (n + 1) / ((n + 1 : ℕ) : ℝ) := by
  intro n
  by_cases hn0 : n = 0
  · subst hn0
    norm_num [PA, fA, gA, relGrowth]
  · by_cases hn1 : n = 1
    · subst hn1
      norm_num [PA, fA, gA, relGrowth]
    · have e1 : PA (n + 1) = 0 := by
        have h10 : n + 1 ≠ 0 := by omega
        have h11 : n + 1 ≠ 1 := by omega
        simp only [PA, ite_eq_right h10, ite_eq_right h11]
      have e2 : PA n = 0 := by simp [PA, hn0, hn1]
      rw [e1, e2]
      simp

private theorem hA_g : ∀ n, 0 < gA (n + 1) := fun n => by norm_num [gA]

private theorem hA_f : ∀ n, 0 ≤ fA (n + 1) := by
  intro n
  by_cases h : n + 1 = 1
  · have e : fA (n + 1) = 2 := by simp only [fA, ite_eq_left h]
    rw [e]
    norm_num
  · simp only [fA, ite_eq_right h, le_refl]

private theorem hA_f1 : 0 < fA 1 := by norm_num [fA]

private theorem hA_thm :
    ((∀ n, relGrowth fA gA (n + 1) ≤ relGrowth fA gA (n + 2)) → 1 ≤ vmr PA) ∧
    ((∀ n, relGrowth fA gA (n + 2) ≤ relGrowth fA gA (n + 1)) → vmr PA ≤ 1) ∧
    ((∀ n, relGrowth fA gA (n + 1) ≤ relGrowth fA gA (n + 2)) →
      (vmr PA = 1 ↔ ∃ c, ∀ n, relGrowth fA gA (n + 1) = c)) ∧
    ((∀ n, relGrowth fA gA (n + 2) ≤ relGrowth fA gA (n + 1)) →
      (vmr PA = 1 ↔ ∃ c, ∀ n, relGrowth fA gA (n + 1) = c)) ∧
    (1 < vmr PA → ∃ n, relGrowth fA gA (n + 1) < relGrowth fA gA (n + 2)) ∧
    (vmr PA < 1 → ∃ n, relGrowth fA gA (n + 2) < relGrowth fA gA (n + 1)) ∧
    (vmr PA = 1 → (∃ c, ∀ n, relGrowth fA gA (n + 1) = c) ∨
      ((∃ n, relGrowth fA gA (n + 1) < relGrowth fA gA (n + 2)) ∧
        (∃ n, relGrowth fA gA (n + 2) < relGrowth fA gA (n + 1)))) :=
  vmr_autoregulation fA gA PA hA_g hA_f hA_f1 hA_nonneg hA_sum hA_bal hA_Mean hA_Second

private theorem hA_noninc : ∀ n, relGrowth fA gA (n + 2) ≤ relGrowth fA gA (n + 1) := by
  intro n
  by_cases hn : n = 0
  · subst hn
    norm_num [relGrowth, fA, gA]
  · have e1 : fA (n + 1) = 0 := by
      have h : n + 1 ≠ 1 := by omega
      simp only [fA, ite_eq_right h]
    have e2 : fA (n + 2) = 0 := by
      have h : n + 2 ≠ 1 := by omega
      simp only [fA, ite_eq_right h]
    simp [relGrowth, gA, e1, e2]

/-- The two-point instance is strictly sub-Poisson. -/
example : vmr PA < 1 := by
  rw [hA_vmr]
  norm_num

/-- The two-point instance satisfies the nonincreasing-growth bound. -/
example : vmr PA ≤ 1 := hA_thm.2.1 hA_noninc

/-- The two-point instance has negative autoregulation at some level. -/
example : ∃ n, relGrowth fA gA (n + 2) < relGrowth fA gA (n + 1) :=
  hA_thm.2.2.2.2.2.1 (by rw [hA_vmr]; norm_num)

/-- Level one witnesses the negative autoregulation directly. -/
example : relGrowth fA gA 2 < relGrowth fA gA 1 := by
  norm_num [relGrowth, fA, gA]

/-- The two-point growth rate is not constant. -/
private theorem hA_notconst : ¬∃ c, ∀ n, relGrowth fA gA (n + 1) = c := by
  intro ⟨c, hc⟩
  have e1 := hc 0
  have e2 := hc 1
  norm_num [relGrowth, fA, gA] at e1 e2
  linarith [e1, e2]

example : ¬∃ c, ∀ n, relGrowth fA gA (n + 1) = c := hA_notconst

/-- The equality case correctly rules out `VMR = 1` for the two-point instance. -/
example : vmr PA ≠ 1 := mt (hA_thm.2.2.2.1 hA_noninc).mp hA_notconst

/-- Birth rates for the four-point instance: `h = (1/2, 1, 6, 0, …)`. -/
private noncomputable def fB : ℕ → ℝ :=
  fun n => if n = 1 then 1 / 2 else if n = 2 then 1 else if n = 3 then 6 else 0

/-- Degradation rates for the four-point instance. -/
private noncomputable def gB : ℕ → ℝ := fun _ => 1

/-- Stationary law for the four-point instance: masses `4/9, 2/9, 1/9, 2/9`. -/
private noncomputable def PB : ℕ → ℝ :=
  fun n => if n = 0 then 4 / 9 else if n = 1 then 2 / 9 else
    if n = 2 then 1 / 9 else if n = 3 then 2 / 9 else 0

private theorem outsideB4 (b : ℕ) (hb : b ∉ Finset.range 4) : PB b = 0 := by
  simp only [Finset.mem_range, not_lt] at hb
  have hb0 : b ≠ 0 := by omega
  have hb1 : b ≠ 1 := by omega
  have hb2 : b ≠ 2 := by omega
  have hb3 : b ≠ 3 := by omega
  simp [PB, hb0, hb1, hb2, hb3]

private theorem hB_sum : ∑' n, PB n = 1 := by
  have h : HasSum PB 1 := by
    have h2 : HasSum PB (∑ i ∈ Finset.range 4, PB i) :=
      hasSum_sum_of_ne_finset_zero (s := Finset.range 4) (fun b hb => outsideB4 b hb)
    rw [show (∑ i ∈ Finset.range 4, PB i) = 1 from by
      norm_num [Finset.sum_range_succ, PB]] at h2
    exact h2
  exact h.tsum_eq

private theorem hB_hasMean : HasSum (fun n : ℕ => (n : ℝ) * PB n) (10 / 9) := by
  have h2 : HasSum (fun n : ℕ => (n : ℝ) * PB n)
      (∑ i ∈ Finset.range 4, (i : ℝ) * PB i) :=
    hasSum_sum_of_ne_finset_zero (s := Finset.range 4) (fun b hb => by
      rw [outsideB4 b hb, mul_zero])
  rw [show (∑ i ∈ Finset.range 4, (i : ℝ) * PB i) = 10 / 9 from by
    norm_num [Finset.sum_range_succ, PB]] at h2
  exact h2

private theorem hB_mean : statMean PB = 10 / 9 := by
  simp only [statMean]
  exact hB_hasMean.tsum_eq

private theorem hB_Mean : Summable (fun n : ℕ => (n : ℝ) * PB n) :=
  hB_hasMean.summable

private theorem hB_hasSecond : HasSum (fun n : ℕ => (n : ℝ) ^ 2 * PB n) (8 / 3) := by
  have h2 : HasSum (fun n : ℕ => (n : ℝ) ^ 2 * PB n)
      (∑ i ∈ Finset.range 4, (i : ℝ) ^ 2 * PB i) :=
    hasSum_sum_of_ne_finset_zero (s := Finset.range 4) (fun b hb => by
      rw [outsideB4 b hb, mul_zero])
  rw [show (∑ i ∈ Finset.range 4, (i : ℝ) ^ 2 * PB i) = 8 / 3 from by
    norm_num [Finset.sum_range_succ, PB]] at h2
  exact h2

private theorem hB_Second : Summable (fun n : ℕ => (n : ℝ) ^ 2 * PB n) :=
  hB_hasSecond.summable

private theorem hB_var : statVariance PB = 116 / 81 := by
  have h : HasSum (fun n : ℕ => (((n : ℝ) - 10 / 9) ^ 2 * PB n)) (116 / 81) := by
    have h2 : HasSum (fun n : ℕ => (((n : ℝ) - 10 / 9) ^ 2 * PB n))
        (∑ i ∈ Finset.range 4, (((i : ℝ) - 10 / 9) ^ 2 * PB i)) :=
      hasSum_sum_of_ne_finset_zero (s := Finset.range 4) (fun b hb => by
        rw [outsideB4 b hb, mul_zero])
    rw [show (∑ i ∈ Finset.range 4, (((i : ℝ) - 10 / 9) ^ 2 * PB i)) = 116 / 81 from by
      norm_num [Finset.sum_range_succ, PB]] at h2
    exact h2
  simp only [statVariance, hB_mean]
  exact h.tsum_eq

private theorem hB_vmr : vmr PB = 58 / 45 := by
  simp only [vmr, hB_mean, hB_var]
  norm_num

private theorem hB_nonneg : ∀ n, 0 ≤ PB n := by
  intro n
  by_cases hn0 : n = 0
  · subst hn0
    norm_num [PB]
  · by_cases hn1 : n = 1
    · subst hn1
      norm_num [PB]
    · by_cases hn2 : n = 2
      · subst hn2
        norm_num [PB]
      · by_cases hn3 : n = 3
        · subst hn3
          norm_num [PB]
        · simp [PB, hn0, hn1, hn2, hn3]

private theorem hB_bal : ∀ n, PB (n + 1)
    = PB n * relGrowth fB gB (n + 1) / ((n + 1 : ℕ) : ℝ) := by
  intro n
  by_cases hn0 : n = 0
  · subst hn0
    norm_num [PB, fB, gB, relGrowth]
  · by_cases hn1 : n = 1
    · subst hn1
      norm_num [PB, fB, gB, relGrowth]
    · by_cases hn2 : n = 2
      · subst hn2
        norm_num [PB, fB, gB, relGrowth]
      · by_cases hn3 : n = 3
        · subst hn3
          norm_num [PB, fB, gB, relGrowth]
        · have e1 : PB (n + 1) = 0 := by
            have c0 : n + 1 ≠ 0 := by omega
            have c1 : n + 1 ≠ 1 := by omega
            have c2 : n + 1 ≠ 2 := by omega
            have c3 : n + 1 ≠ 3 := by omega
            simp only [PB, ite_eq_right c0, ite_eq_right c1, ite_eq_right c2,
              ite_eq_right c3]
          have e2 : PB n = 0 := by simp [PB, hn0, hn1, hn2, hn3]
          rw [e1, e2]
          simp

private theorem hB_g : ∀ n, 0 < gB (n + 1) := fun n => by norm_num [gB]

private theorem hB_f : ∀ n, 0 ≤ fB (n + 1) := by
  intro n
  by_cases h1 : n + 1 = 1
  · have e : fB (n + 1) = 1 / 2 := by simp only [fB, ite_eq_left h1]
    rw [e]
    norm_num
  · by_cases h2 : n + 1 = 2
    · have e : fB (n + 1) = 1 := by
        simp only [fB, ite_eq_right h1, ite_eq_left h2]
      rw [e]
      norm_num
    · by_cases h3 : n + 1 = 3
      · have e : fB (n + 1) = 6 := by
          simp only [fB, ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
        rw [e]
        norm_num
      · simp only [fB, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, le_refl]

private theorem hB_f1 : 0 < fB 1 := by norm_num [fB]

private theorem hB_thm :
    ((∀ n, relGrowth fB gB (n + 1) ≤ relGrowth fB gB (n + 2)) → 1 ≤ vmr PB) ∧
    ((∀ n, relGrowth fB gB (n + 2) ≤ relGrowth fB gB (n + 1)) → vmr PB ≤ 1) ∧
    ((∀ n, relGrowth fB gB (n + 1) ≤ relGrowth fB gB (n + 2)) →
      (vmr PB = 1 ↔ ∃ c, ∀ n, relGrowth fB gB (n + 1) = c)) ∧
    ((∀ n, relGrowth fB gB (n + 2) ≤ relGrowth fB gB (n + 1)) →
      (vmr PB = 1 ↔ ∃ c, ∀ n, relGrowth fB gB (n + 1) = c)) ∧
    (1 < vmr PB → ∃ n, relGrowth fB gB (n + 1) < relGrowth fB gB (n + 2)) ∧
    (vmr PB < 1 → ∃ n, relGrowth fB gB (n + 2) < relGrowth fB gB (n + 1)) ∧
    (vmr PB = 1 → (∃ c, ∀ n, relGrowth fB gB (n + 1) = c) ∨
      ((∃ n, relGrowth fB gB (n + 1) < relGrowth fB gB (n + 2)) ∧
        (∃ n, relGrowth fB gB (n + 2) < relGrowth fB gB (n + 1)))) :=
  vmr_autoregulation fB gB PB hB_g hB_f hB_f1 hB_nonneg hB_sum hB_bal hB_Mean hB_Second

/-- The four-point instance is strictly super-Poisson. -/
example : 1 < vmr PB := by
  rw [hB_vmr]
  norm_num

/-- The four-point instance has positive autoregulation at some level. -/
example : ∃ n, relGrowth fB gB (n + 1) < relGrowth fB gB (n + 2) :=
  hB_thm.2.2.2.2.1 (by rw [hB_vmr]; norm_num)

/-- Levels one and two witness the positive autoregulation directly. -/
example : relGrowth fB gB 1 < relGrowth fB gB 2 ∧
    relGrowth fB gB 2 < relGrowth fB gB 3 := by
  norm_num [relGrowth, fB, gB]

/-- Birth rates for the three-point instance: `h = (2/5, 1, 0, …)`. -/
private noncomputable def fC : ℕ → ℝ :=
  fun n => if n = 1 then 2 / 5 else if n = 2 then 1 else 0

/-- Degradation rates for the three-point instance. -/
private noncomputable def gC : ℕ → ℝ := fun _ => 1

/-- Stationary law for the three-point instance: masses `5/8, 1/4, 1/8`. -/
private noncomputable def PC : ℕ → ℝ :=
  fun n => if n = 0 then 5 / 8 else if n = 1 then 1 / 4 else if n = 2 then 1 / 8 else 0

private theorem outsideC3 (b : ℕ) (hb : b ∉ Finset.range 3) : PC b = 0 := by
  simp only [Finset.mem_range, not_lt] at hb
  have hb0 : b ≠ 0 := by omega
  have hb1 : b ≠ 1 := by omega
  have hb2 : b ≠ 2 := by omega
  simp [PC, hb0, hb1, hb2]

private theorem hC_sum : ∑' n, PC n = 1 := by
  have h : HasSum PC 1 := by
    have h2 : HasSum PC (∑ i ∈ Finset.range 3, PC i) :=
      hasSum_sum_of_ne_finset_zero (s := Finset.range 3) (fun b hb => outsideC3 b hb)
    rw [show (∑ i ∈ Finset.range 3, PC i) = 1 from by
      norm_num [Finset.sum_range_succ, PC]] at h2
    exact h2
  exact h.tsum_eq

private theorem hC_hasMean : HasSum (fun n : ℕ => (n : ℝ) * PC n) (1 / 2) := by
  have h2 : HasSum (fun n : ℕ => (n : ℝ) * PC n)
      (∑ i ∈ Finset.range 3, (i : ℝ) * PC i) :=
    hasSum_sum_of_ne_finset_zero (s := Finset.range 3) (fun b hb => by
      rw [outsideC3 b hb, mul_zero])
  rw [show (∑ i ∈ Finset.range 3, (i : ℝ) * PC i) = 1 / 2 from by
    norm_num [Finset.sum_range_succ, PC]] at h2
  exact h2

private theorem hC_mean : statMean PC = 1 / 2 := by
  simp only [statMean]
  exact hC_hasMean.tsum_eq

private theorem hC_Mean : Summable (fun n : ℕ => (n : ℝ) * PC n) :=
  hC_hasMean.summable

private theorem hC_hasSecond : HasSum (fun n : ℕ => (n : ℝ) ^ 2 * PC n) (3 / 4) := by
  have h2 : HasSum (fun n : ℕ => (n : ℝ) ^ 2 * PC n)
      (∑ i ∈ Finset.range 3, (i : ℝ) ^ 2 * PC i) :=
    hasSum_sum_of_ne_finset_zero (s := Finset.range 3) (fun b hb => by
      rw [outsideC3 b hb, mul_zero])
  rw [show (∑ i ∈ Finset.range 3, (i : ℝ) ^ 2 * PC i) = 3 / 4 from by
    norm_num [Finset.sum_range_succ, PC]] at h2
  exact h2

private theorem hC_Second : Summable (fun n : ℕ => (n : ℝ) ^ 2 * PC n) :=
  hC_hasSecond.summable

private theorem hC_var : statVariance PC = 1 / 2 := by
  have h : HasSum (fun n : ℕ => (((n : ℝ) - 1 / 2) ^ 2 * PC n)) (1 / 2) := by
    have h2 : HasSum (fun n : ℕ => (((n : ℝ) - 1 / 2) ^ 2 * PC n))
        (∑ i ∈ Finset.range 3, (((i : ℝ) - 1 / 2) ^ 2 * PC i)) :=
      hasSum_sum_of_ne_finset_zero (s := Finset.range 3) (fun b hb => by
        rw [outsideC3 b hb, mul_zero])
    rw [show (∑ i ∈ Finset.range 3, (((i : ℝ) - 1 / 2) ^ 2 * PC i)) = 1 / 2 from by
      norm_num [Finset.sum_range_succ, PC]] at h2
    exact h2
  simp only [statVariance, hC_mean]
  exact h.tsum_eq

private theorem hC_vmr : vmr PC = 1 := by
  simp only [vmr, hC_mean, hC_var]
  norm_num

private theorem hC_nonneg : ∀ n, 0 ≤ PC n := by
  intro n
  by_cases hn0 : n = 0
  · subst hn0
    norm_num [PC]
  · by_cases hn1 : n = 1
    · subst hn1
      norm_num [PC]
    · by_cases hn2 : n = 2
      · subst hn2
        norm_num [PC]
      · simp [PC, hn0, hn1, hn2]

private theorem hC_bal : ∀ n, PC (n + 1)
    = PC n * relGrowth fC gC (n + 1) / ((n + 1 : ℕ) : ℝ) := by
  intro n
  by_cases hn0 : n = 0
  · subst hn0
    norm_num [PC, fC, gC, relGrowth]
  · by_cases hn1 : n = 1
    · subst hn1
      norm_num [PC, fC, gC, relGrowth]
    · by_cases hn2 : n = 2
      · subst hn2
        norm_num [PC, fC, gC, relGrowth]
      · have e1 : PC (n + 1) = 0 := by
          have c0 : n + 1 ≠ 0 := by omega
          have c1 : n + 1 ≠ 1 := by omega
          have c2 : n + 1 ≠ 2 := by omega
          simp only [PC, ite_eq_right c0, ite_eq_right c1, ite_eq_right c2]
        have e2 : PC n = 0 := by simp [PC, hn0, hn1, hn2]
        rw [e1, e2]
        simp

private theorem hC_g : ∀ n, 0 < gC (n + 1) := fun n => by norm_num [gC]

private theorem hC_f : ∀ n, 0 ≤ fC (n + 1) := by
  intro n
  by_cases h1 : n + 1 = 1
  · have e : fC (n + 1) = 2 / 5 := by simp only [fC, ite_eq_left h1]
    rw [e]
    norm_num
  · by_cases h2 : n + 1 = 2
    · have e : fC (n + 1) = 1 := by
        simp only [fC, ite_eq_right h1, ite_eq_left h2]
      rw [e]
      norm_num
    · simp only [fC, ite_eq_right h1, ite_eq_right h2, le_refl]

private theorem hC_f1 : 0 < fC 1 := by norm_num [fC]

private theorem hC_thm :
    ((∀ n, relGrowth fC gC (n + 1) ≤ relGrowth fC gC (n + 2)) → 1 ≤ vmr PC) ∧
    ((∀ n, relGrowth fC gC (n + 2) ≤ relGrowth fC gC (n + 1)) → vmr PC ≤ 1) ∧
    ((∀ n, relGrowth fC gC (n + 1) ≤ relGrowth fC gC (n + 2)) →
      (vmr PC = 1 ↔ ∃ c, ∀ n, relGrowth fC gC (n + 1) = c)) ∧
    ((∀ n, relGrowth fC gC (n + 2) ≤ relGrowth fC gC (n + 1)) →
      (vmr PC = 1 ↔ ∃ c, ∀ n, relGrowth fC gC (n + 1) = c)) ∧
    (1 < vmr PC → ∃ n, relGrowth fC gC (n + 1) < relGrowth fC gC (n + 2)) ∧
    (vmr PC < 1 → ∃ n, relGrowth fC gC (n + 2) < relGrowth fC gC (n + 1)) ∧
    (vmr PC = 1 → (∃ c, ∀ n, relGrowth fC gC (n + 1) = c) ∨
      ((∃ n, relGrowth fC gC (n + 1) < relGrowth fC gC (n + 2)) ∧
        (∃ n, relGrowth fC gC (n + 2) < relGrowth fC gC (n + 1)))) :=
  vmr_autoregulation fC gC PC hC_g hC_f hC_f1 hC_nonneg hC_sum hC_bal hC_Mean hC_Second

/-- The three-point growth rate is not constant. -/
private theorem hC_notconst : ¬∃ c, ∀ n, relGrowth fC gC (n + 1) = c := by
  intro ⟨c, hc⟩
  have e1 := hc 0
  have e2 := hc 1
  norm_num [relGrowth, fC, gC] at e1 e2
  linarith [e1, e2]

/-- The three-point instance has unit variance-to-mean ratio. -/
example : vmr PC = 1 := hC_vmr

/-- The three-point instance exhibits both autoregulation signs. -/
example : (∃ n, relGrowth fC gC (n + 1) < relGrowth fC gC (n + 2)) ∧
    (∃ n, relGrowth fC gC (n + 2) < relGrowth fC gC (n + 1)) := by
  have d := hC_thm.2.2.2.2.2.2 hC_vmr
  cases d with
  | inl hc => exact absurd hc hC_notconst
  | inr h => exact h

/-- Levels one and two witness the two autoregulation signs directly. -/
example : relGrowth fC gC 1 < relGrowth fC gC 2 ∧
    relGrowth fC gC 3 < relGrowth fC gC 2 := by
  norm_num [relGrowth, fC, gC]

/-- Strict super-Poisson conclusion from a strict increase under nondecreasing growth. -/
private theorem vmr_gt_one_of_nondec (f g P : ℕ → ℝ)
    (hg : ∀ n, 0 < g (n + 1))
    (hf : ∀ n, 0 ≤ f (n + 1))
    (hf1 : 0 < f 1)
    (hP_nonneg : ∀ n, 0 ≤ P n)
    (hP_sum : ∑' n, P n = 1)
    (hP_bal : ∀ n, P (n + 1) = P n * relGrowth f g (n + 1) / ((n + 1 : ℕ) : ℝ))
    (hMean : Summable (fun n : ℕ => (n : ℝ) * P n))
    (hSecond : Summable (fun n : ℕ => (n : ℝ) ^ 2 * P n))
    (hmono : ∀ n, relGrowth f g (n + 1) ≤ relGrowth f g (n + 2))
    (hstrict : ∃ n, relGrowth f g (n + 1) < relGrowth f g (n + 2)) :
    1 < vmr P := by
  have h := vmr_autoregulation f g P hg hf hf1 hP_nonneg hP_sum hP_bal hMean hSecond
  have hge := h.1 hmono
  have hne : vmr P ≠ 1 := by
    intro heq
    have hc := (h.2.2.1 hmono).mp heq
    obtain ⟨c, hc⟩ := hc
    obtain ⟨n, hn⟩ := hstrict
    have e2 : relGrowth f g (n + 2) = c := hc (n + 1)
    rw [hc n, e2] at hn
    exact (lt_irrefl c) hn
  exact lt_of_le_of_ne hge (Ne.symm hne)

/-- Strict sub-Poisson conclusion from a strict decrease under nonincreasing growth. -/
private theorem vmr_lt_one_of_noninc (f g P : ℕ → ℝ)
    (hg : ∀ n, 0 < g (n + 1))
    (hf : ∀ n, 0 ≤ f (n + 1))
    (hf1 : 0 < f 1)
    (hP_nonneg : ∀ n, 0 ≤ P n)
    (hP_sum : ∑' n, P n = 1)
    (hP_bal : ∀ n, P (n + 1) = P n * relGrowth f g (n + 1) / ((n + 1 : ℕ) : ℝ))
    (hMean : Summable (fun n : ℕ => (n : ℝ) * P n))
    (hSecond : Summable (fun n : ℕ => (n : ℝ) ^ 2 * P n))
    (hmono : ∀ n, relGrowth f g (n + 2) ≤ relGrowth f g (n + 1))
    (hstrict : ∃ n, relGrowth f g (n + 2) < relGrowth f g (n + 1)) :
    vmr P < 1 := by
  have h := vmr_autoregulation f g P hg hf hf1 hP_nonneg hP_sum hP_bal hMean hSecond
  have hle := h.2.1 hmono
  have hne : vmr P ≠ 1 := by
    intro heq
    have hc := (h.2.2.2.1 hmono).mp heq
    obtain ⟨c, hc⟩ := hc
    obtain ⟨n, hn⟩ := hstrict
    have e2 : relGrowth f g (n + 2) = c := hc (n + 1)
    rw [hc n, e2] at hn
    exact (lt_irrefl c) hn
  exact lt_of_le_of_ne hle hne

end DomainsTest.Biology.VarianceMeanAutoregulation
