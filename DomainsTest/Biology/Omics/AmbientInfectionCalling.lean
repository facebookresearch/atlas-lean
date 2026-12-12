/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Omics.AmbientInfectionCalling
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-! # Tests for the binomial test for infected cells under ambient contamination

Worked cases for every definition of `Domains.Biology.Omics.AmbientInfectionCalling`:

* a four-barcode, two-gene count table whose empty barcodes (fewer than `50` transcripts) are
  the first and the third; a barcode with exactly `50` transcripts is not empty; a gene without
  ambient transcripts gets the proportion `0`, so the page's `0 < Pⱼ < 1` fails for it;
* programs with the ambient profile appended, and a usage fit with residual `0` whose ambient
  fraction is `2 / 5`;
* thresholds of `Bin(2, 1/2)`, `Bin(3, 1/2)`, `Bin(n, 0)` and `Bin(n, 1)` at several levels,
  the strict inequality of a call, and the false-positive bound attained with equality;
* sensitivities computed from point masses (success probabilities `0` and `1`), which separate
  the cell's own transcripts from the ambient ones and the strict from the weak inequality, and
  from the explicit convolution sum (`1/4` for one own transcript and two ambient ones).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open Domains.Biology.Omics.AmbientInfectionCalling
open MathlibExt.Biology.CancerGenomics.DetectionPower (binomPmf criticalCount upperTail
  upperTail_eq_one_sub_sum upperTail_eq_zero upperTail_zero)
open Convexity.StdSimplex (normalizeWeightsOrZero normalizeWeightsOrZero_eq_div)
open scoped unitInterval

namespace DomainsTest.Biology.Omics.AmbientInfectionCalling

/-! ### Ambient profile -/

/-- Four barcodes and two genes: totals `4`, `60`, `49` and `50`. -/
def counts : Fin 4 → Fin 2 → ℕ := ![![3, 1], ![60, 0], ![0, 49], ![25, 25]]

-- Barcodes `0` and `2` are empty; barcode `3`, with exactly `50` transcripts, is not.
example : emptyBarcodes counts univ 50 = {0, 2} := by decide

example : emptyBarcodes counts {1, 3} 50 = ∅ := by decide

-- Raising the cutoff past `50` makes barcode `3` empty too.
example : emptyBarcodes counts univ 51 = {0, 2, 3} := by decide

example : ambientCount counts univ 50 0 = 3 := by decide

example : ambientCount counts univ 50 1 = 50 := by decide

theorem total_counts : ∑ j, ambientCount counts univ 50 j = 53 := by decide

theorem profile_zero : ambientProfile counts univ 50 0 = 3 / 53 := by
  rw [ambientProfile, normalizeWeightsOrZero_eq_div, Fin.sum_univ_two]
  have h0 : ambientCount counts univ 50 0 = 3 := by decide
  have h1 : ambientCount counts univ 50 1 = 50 := by decide
  rw [h0, h1]
  norm_num

theorem profile_one : ambientProfile counts univ 50 1 = 50 / 53 := by
  rw [ambientProfile, normalizeWeightsOrZero_eq_div, Fin.sum_univ_two]
  have h0 : ambientCount counts univ 50 0 = 3 := by decide
  have h1 : ambientCount counts univ 50 1 = 50 := by decide
  rw [h0, h1]
  norm_num

-- The viral share of gene `1` (`50` of the `53` ambient transcripts).
example : viralShare counts univ 50 {1} = 50 / 53 := by
  rw [viralShare, sum_singleton, profile_one]

example : viralShare counts univ 50 ∅ = 0 := sum_empty

example : ∑ j, ambientProfile counts univ 50 j = 1 :=
  sum_ambientProfile (by rw [total_counts]; norm_num)

example : 0 < ambientProfile counts univ 50 0 ∧ ambientProfile counts univ 50 0 < 1 := by
  rw [profile_zero]; norm_num

example : 0 < ambientProfile counts univ 50 0 ∧ ambientProfile counts univ 50 0 < 1 :=
  (ambientProfile_pos_and_lt_one_iff counts univ 50 0).2 (by decide)

/-- Two empty barcodes whose transcripts all fall on gene `0`. -/
def oneGene : Fin 2 → Fin 2 → ℕ := ![![4, 0], ![2, 0]]

-- A gene without ambient transcripts has proportion `0`, not `0 < Pⱼ`.
example : ambientProfile oneGene univ 50 1 = 0 := by
  rw [ambientProfile_eq_div]
  have h : ambientCount oneGene univ 50 1 = 0 := by decide
  rw [h]
  simp

example : ¬ (0 < ambientProfile oneGene univ 50 1 ∧ ambientProfile oneGene univ 50 1 < 1) := by
  rw [ambientProfile_pos_and_lt_one_iff]
  decide

-- The only gene with ambient transcripts has proportion `1`.
example : ambientProfile oneGene univ 50 0 = 1 := by
  rw [ambientProfile_eq_div, Fin.sum_univ_two]
  have h0 : ambientCount oneGene univ 50 0 = 6 := by decide
  have h1 : ambientCount oneGene univ 50 1 = 0 := by decide
  rw [h0, h1]
  norm_num

-- With cutoff `0` no barcode is empty, and the profile is zero.
example : ambientProfile counts univ 0 0 = 0 := by
  rw [ambientProfile_eq_div]
  have h : ambientCount counts univ 0 0 = 0 := by decide
  rw [h]
  simp

example : ∑ j, ambientProfile counts univ 0 j ≤ 1 := sum_ambientProfile_le_one _ _ _

example : viralShare counts univ 50 {0, 1} ≤ 1 := viralShare_le_one _ _ _ _

example : 0 ≤ viralShare counts univ 50 {0} := viralShare_nonneg _ _ _ _

example (j : Fin 2) : ambientProfile counts univ 50 j ≤ 1 := ambientProfile_le_one _ _ _ j

example (j : Fin 2) : 0 ≤ ambientProfile oneGene univ 50 j := ambientProfile_nonneg _ _ _ j

/-! ### Ambient fraction -/

/-- One program over two genes, with entries `2` and `6`. -/
noncomputable def program : Fin 1 → Fin 2 → ℝ := fun _ => ![2, 6]

/-- The profile `(1/2, 1/2)`. -/
noncomputable def half : Fin 2 → ℝ := ![1 / 2, 1 / 2]

-- The program row is divided by its sum `8`.
example : augmentedPrograms program half (some 0) = ![1 / 4, 3 / 4] := by
  funext j
  fin_cases j <;>
    norm_num [augmentedPrograms, normalizeWeightsOrZero_eq_div, program, Fin.sum_univ_two]

-- The appended row is the profile itself.
example : augmentedPrograms program half none = half :=
  augmentedPrograms_none (by simp [half, Fin.sum_univ_two]; norm_num)

-- A profile that does not sum to one is normalized too.
example : augmentedPrograms program ![1, 3] none = ![1 / 4, 3 / 4] := by
  funext j
  fin_cases j <;> norm_num [augmentedPrograms, normalizeWeightsOrZero_eq_div, Fin.sum_univ_two]

example : ∑ j, augmentedPrograms program half (some 0) j = 1 :=
  sum_augmentedPrograms_some half (by simp [program, Fin.sum_univ_two]; norm_num)

-- A zero program stays zero.
example : augmentedPrograms (fun _ : Fin 1 => (0 : Fin 2 → ℝ)) half (some 0) = 0 := by
  funext j
  simp [augmentedPrograms, normalizeWeightsOrZero]

/-- The rows `e₀` (ambient, `none`) and `e₁` (the program `some 0`). -/
def rows : Option (Fin 1) → Fin 2 → ℝ
  | none => ![1, 0]
  | some _ => ![0, 1]

/-- The usage `2` on the ambient row and `3` on the program. -/
def usage : Option (Fin 1) → ℝ
  | none => 2
  | some _ => 3

-- The counts `(2, 3)` are fitted exactly, so the usage minimizes the residual.
theorem usage_fit : IsUsageFit rows ![2, 3] usage := by
  refine ⟨fun o => by cases o <;> norm_num [usage], fun v _ => ?_⟩
  have h : Domains.Biology.Omics.ConsensusNMF.residual rows ![2, 3] usage = 0 := by
    simp [Domains.Biology.Omics.ConsensusNMF.residual,
      Cslib.Bioinformatics.MutationalSignatures.ARDNMF.recon, Fin.sum_univ_two, rows, usage]
  simp only [Set.mem_ofPred_eq, h]
  exact sum_nonneg fun _ _ => sq_nonneg _

example : ambientFraction usage = 2 / 5 := by
  rw [ambientFraction, normalizeWeightsOrZero_eq_div, Fintype.sum_option]
  simp [usage]
  norm_num

-- The usage `3` on the ambient row is not a fit: its residual is `1`, not the minimum `0`.
example : ¬ IsUsageFit rows ![2, 3] (fun o => match o with | none => 3 | some _ => 3) := by
  rintro ⟨-, h⟩
  have := h (show usage ∈ Set.Ici 0 from fun o => by cases o <;> norm_num [usage])
  simp [Domains.Biology.Omics.ConsensusNMF.residual,
    Cslib.Bioinformatics.MutationalSignatures.ARDNMF.recon, Fin.sum_univ_two, rows, usage] at this
  norm_num at this

-- The counts `(-1, 3)` are fitted exactly by the usage `(-1, 3)`, which is not a fit: usages
-- are nonnegative.
example : ¬ IsUsageFit rows ![-1, 3] (fun o => match o with | none => -1 | some _ => 3) :=
  fun h => by have := h.1 none; norm_num at this

/-- The usage `0` on the ambient row and `3` on the program. -/
def clamped : Option (Fin 1) → ℝ
  | none => 0
  | some _ => 3

-- The nonnegative fit of `(-1, 3)` puts `0` on the ambient row, with residual `1`.
theorem clamped_fit : IsUsageFit rows ![-1, 3] clamped := by
  refine ⟨fun o => by cases o <;> norm_num [clamped], fun v hv => ?_⟩
  have h0 : (0 : ℝ) ≤ v none := hv none
  simp only [Domains.Biology.Omics.ConsensusNMF.residual,
    Cslib.Bioinformatics.MutationalSignatures.ARDNMF.recon, Fin.sum_univ_two, Fintype.sum_option,
    Fintype.sum_unique, rows, clamped, Set.mem_ofPred_eq]
  norm_num
  nlinarith [sq_nonneg (3 - v (some 0)), sq_nonneg (v none)]

example : ambientFraction clamped = 0 := by
  rw [ambientFraction, normalizeWeightsOrZero_eq_div]
  simp [clamped]

example : ambientFraction (0 : Option (Fin 1) → ℝ) = 0 := by
  simp [ambientFraction, normalizeWeightsOrZero]

-- All usage on the ambient row gives the fraction `1`.
example :
    ambientFraction (fun o : Option (Fin 1) => match o with | none => 5 | some _ => 0) = 1 := by
  rw [ambientFraction, normalizeWeightsOrZero_eq_div, Fintype.sum_option]
  norm_num

example : ∃ u, IsUsageFit rows ![2, 3] u := exists_isUsageFit rows _

example : 0 ≤ ambientFraction usage ∧ ambientFraction usage ≤ 1 :=
  have hu : 0 ≤ usage := fun o => by cases o <;> norm_num [usage]
  ⟨ambientFraction_nonneg hu, ambientFraction_le_one hu⟩

/-! ### Thresholds -/

/-- If `upperTail n p m ≤ f` and `f < upperTail n p k` for every `k < m`, then
`criticalCount n p f = m`. -/
theorem criticalCount_eq {n m : ℕ} {p f : ℝ} (hin : upperTail n p m ≤ f)
    (hout : ∀ k < m, f < upperTail n p k) : criticalCount n p f = m := by
  apply le_antisymm (Nat.sInf_le hin)
  refine le_csInf ⟨m, hin⟩ fun k hk => ?_
  by_contra h
  exact (hout k (not_le.mp h)).not_ge hk

theorem tail21 : upperTail 2 (1 / 2) 1 = 3 / 4 := by
  rw [upperTail_eq_one_sub_sum]; norm_num [binomPmf, sum_range_succ]

theorem tail22 : upperTail 2 (1 / 2) 2 = 1 / 4 := by
  rw [upperTail_eq_one_sub_sum]; norm_num [binomPmf, sum_range_succ]

theorem tail31 : upperTail 3 (1 / 2) 1 = 7 / 8 := by
  rw [upperTail_eq_one_sub_sum]; norm_num [binomPmf, sum_range_succ]

theorem tail32 : upperTail 3 (1 / 2) 2 = 1 / 2 := by
  rw [upperTail_eq_one_sub_sum]; norm_num [binomPmf, sum_range_succ]

theorem tail33 : upperTail 3 (1 / 2) 3 = 1 / 8 := by
  rw [upperTail_eq_one_sub_sum]; norm_num [binomPmf, sum_range_succ, Nat.choose]

/-- For `Bin(2, 1/2)`, `P(X > 0) = 3/4`, `P(X > 1) = 1/4` and `P(X > 2) = 0`, so the threshold
at level `1/4` is `1`. -/
theorem threshold_2_quarter : infectionThreshold 2 (1 / 2) (1 / 4) = 1 := by
  rw [infectionThreshold, criticalCount_eq (m := 2) (by rw [tail22]) fun k hk => by
    interval_cases k
    · rw [upperTail_zero]; norm_num
    · rw [tail21]; norm_num]

theorem tail23 : upperTail 2 (1 / 2) 3 = 0 := upperTail_eq_zero _ (by norm_num)

theorem threshold_2_eighth : infectionThreshold 2 (1 / 2) (1 / 8) = 2 := by
  rw [infectionThreshold, criticalCount_eq (m := 3) (by rw [tail23]; norm_num) fun k hk => by
    interval_cases k
    · rw [upperTail_zero]; norm_num
    · rw [tail21]; norm_num
    · rw [tail22]; norm_num]

-- The level `0` gives the largest threshold `N = 2`.
example : infectionThreshold 2 (1 / 2) 0 = 2 := by
  rw [infectionThreshold, criticalCount_eq (m := 3) (by rw [tail23]) fun k hk => by
    interval_cases k
    · rw [upperTail_zero]; norm_num
    · rw [tail21]; norm_num
    · rw [tail22]; norm_num]

-- The levels `3/4` and `1` give the threshold `0`.
example : infectionThreshold 2 (1 / 2) (3 / 4) = 0 := by
  rw [infectionThreshold, criticalCount_eq (m := 1) (by rw [tail21]) fun k hk => by
    interval_cases k
    rw [upperTail_zero]; norm_num]

example : infectionThreshold 2 (1 / 2) 1 = 0 := by
  rw [infectionThreshold, criticalCount_eq (m := 0) (by rw [upperTail_zero]) fun k hk => by
    omega]

-- A negative level leaves no admissible count, and the threshold is `0`.
example : infectionThreshold 2 (1 / 2) (-1) = 0 := by
  have h : criticalCount 2 (1 / 2) (-1) = 0 := by
    refine Nat.sInf_eq_zero.2 (Or.inr (Set.eq_empty_of_forall_notMem fun m hm => ?_))
    have : 0 ≤ upperTail 2 (1 / 2) m :=
      MathlibExt.Biology.CancerGenomics.DetectionPower.upperTail_nonneg (by norm_num)
        (by norm_num) m
    simp only [Set.mem_ofPred_eq] at hm
    linarith
  rw [infectionThreshold, h]

theorem threshold_3_quarter : infectionThreshold 3 (1 / 2) (1 / 4) = 2 := by
  rw [infectionThreshold, criticalCount_eq (m := 3) (by rw [tail33]; norm_num) fun k hk => by
    interval_cases k
    · rw [upperTail_zero]; norm_num
    · rw [tail31]; norm_num
    · rw [tail32]; norm_num]

theorem upperTail_prob_zero (n : ℕ) : upperTail n 0 1 = 0 := by
  rw [upperTail, sum_eq_zero fun i hi => by
    have : i ≠ 0 := by simp only [mem_Ico] at hi; omega
    simp [binomPmf, zero_pow this]]

/-- For `0 ≤ f < 1` and success probability `0`, the threshold is `0`: every positive count is a
call. -/
theorem threshold_prob_zero (n : ℕ) {f : ℝ} (hf0 : 0 ≤ f) (hf1 : f < 1) :
    infectionThreshold n 0 f = 0 := by
  rw [infectionThreshold, criticalCount_eq (m := 1) (by rw [upperTail_prob_zero]; exact hf0)
    fun k hk => by
    interval_cases k
    rw [upperTail_zero]; exact hf1]

theorem upperTail_prob_one {n m : ℕ} (hm : m ≤ n) : upperTail n 1 m = 1 := by
  rw [upperTail, sum_eq_single n (fun i hi hin => by
    have : n - i ≠ 0 := by simp only [mem_Ico] at hi; omega
    simp [binomPmf, zero_pow this]) (fun h => absurd (mem_Ico.2 ⟨hm, Nat.lt_succ_self n⟩) h)]
  simp [binomPmf]

/-- For `0 ≤ f < 1` and success probability `1`, the threshold is `n`. -/
theorem threshold_prob_one (n : ℕ) {f : ℝ} (hf0 : 0 ≤ f) (hf1 : f < 1) :
    infectionThreshold n 1 f = n := by
  rw [infectionThreshold, criticalCount_eq (m := n + 1)
    (by rw [upperTail_eq_zero _ (Nat.lt_succ_self n)]; exact hf0)
    fun k hk => by rw [upperTail_prob_one (by omega)]; exact hf1]
  rfl

-- More transcripts raise the threshold: `T = 1` for `N = 2` and `T = 2` for `N = 3`.
example : infectionThreshold 2 (1 / 2) (1 / 4) < infectionThreshold 3 (1 / 2) (1 / 4) := by
  rw [threshold_2_quarter, threshold_3_quarter]; norm_num

example : infectionThreshold 2 (1 / 2) (1 / 4) ≤ infectionThreshold 3 (1 / 2) (1 / 4) :=
  infectionThreshold_mono_trials (by norm_num) (by norm_num) (by norm_num) (by norm_num)

-- A larger null probability raises the threshold: `T = 0` at `p = 0`, `T = 1` at `p = 1/2`.
example : infectionThreshold 2 0 (1 / 4) < infectionThreshold 2 (1 / 2) (1 / 4) := by
  rw [threshold_prob_zero 2 (by norm_num) (by norm_num), threshold_2_quarter]; norm_num

example : infectionThreshold 2 0 (1 / 4) ≤ infectionThreshold 2 (1 / 2) (1 / 4) :=
  infectionThreshold_mono_prob le_rfl (by norm_num) (by norm_num) (by norm_num)

-- A higher level lowers the threshold.
example : infectionThreshold 2 (1 / 2) (1 / 4) < infectionThreshold 2 (1 / 2) (1 / 8) := by
  rw [threshold_2_quarter, threshold_2_eighth]; norm_num

example : infectionThreshold 2 (1 / 2) (1 / 4) ≤ infectionThreshold 2 (1 / 2) (1 / 8) :=
  infectionThreshold_anti_level (by norm_num) (by norm_num) (by norm_num) (by norm_num)

-- The deeper cell with the larger ambient fraction needs more viral transcripts.
example : infectionThreshold 2 (1 * 0) (1 / 4) ≤ infectionThreshold 3 (1 * (1 / 2)) (1 / 4) :=
  infectionThreshold_le_of_le (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num)
    (by norm_num)

example : IsLeast {k : ℕ | binomTail 2 (k + 1) (1 / 2) ≤ 1 / 4} 1 := by
  have h := isLeast_infectionThreshold (N := 2) (p := 1 / 2) (f := 1 / 4) (by norm_num)
    (by norm_num) (by norm_num)
  rwa [threshold_2_quarter] at h

example : binomTail 2 (infectionThreshold 2 (1 / 2) (1 / 4) + 1) (1 / 2) ≤ 1 / 4 :=
  binomTail_infectionThreshold_succ_le (by norm_num) (by norm_num) (by norm_num)

example : (1 / 4 : ℝ) < binomTail 2 (0 + 1) (1 / 2) :=
  lt_binomTail_of_lt_infectionThreshold (by rw [threshold_2_quarter]; norm_num)

example : infectionThreshold 5 (1 / 3) (1 / 10) ≤ 5 := infectionThreshold_le 5 _ (by norm_num)

/-! ### Calls -/

-- With `E = 1` and `A = 1/2` the null law is `Bin(2, 1/2)` and `T = 1` at `f = 1/4`.
example : IsInfectedCall 2 1 (1 / 2) (1 / 4) 2 := by
  change infectionThreshold 2 (1 * (1 / 2)) (1 / 4) < 2
  rw [one_mul, threshold_2_quarter]; norm_num

-- A count equal to the threshold is not a call.
example : ¬ IsInfectedCall 2 1 (1 / 2) (1 / 4) 1 := by
  change ¬ infectionThreshold 2 (1 * (1 / 2)) (1 / 4) < 1
  rw [one_mul, threshold_2_quarter]; norm_num

-- The product `E * A`, not `E` alone, sets the threshold: `E = 1/2, A = 0` gives `T = 0`.
example : IsInfectedCall 2 (1 / 2) 0 (1 / 4) 1 := by
  change infectionThreshold 2 (1 / 2 * 0) (1 / 4) < 1
  rw [mul_zero, threshold_prob_zero 2 (by norm_num) (by norm_num)]; norm_num

-- `E = 0` makes the null probability `0` whatever `A` is, and the threshold `0`.
example : IsInfectedCall 2 0 (1 / 2) (1 / 4) 1 := by
  change infectionThreshold 2 (0 * (1 / 2)) (1 / 4) < 1
  rw [zero_mul, threshold_prob_zero 2 (by norm_num) (by norm_num)]; norm_num

-- At `f = 1/4` the false-positive bound is attained: `P(X > 1) = P(X = 2) = 1/4`.
example : (binomial 2 ⟨1 / 2, by norm_num, by norm_num⟩).real
    {x | IsInfectedCall 2 1 (1 / 2) (1 / 4) x} = 1 / 4 := by
  have hset : {x | IsInfectedCall 2 1 (1 / 2) (1 / 4) x} = {x : ℕ | 2 ≤ x} := by
    ext x
    simp only [Set.mem_ofPred_eq, IsInfectedCall, one_mul, threshold_2_quarter]
    omega
  rw [hset]
  have h := MathlibExt.Probability.Statistics.ExactTests.upperTail_binomial 2 2
    ⟨1 / 2, by norm_num, by norm_num⟩
  rw [MathlibExt.Probability.Statistics.ExactTests.upperTail] at h
  rw [h]
  norm_num [binomTail]

example : (binomial 2 ⟨1 / 2, by norm_num, by norm_num⟩).real
    {x | IsInfectedCall 2 1 (1 / 2) (1 / 4) x} ≤ 1 / 4 :=
  measureReal_isInfectedCall_le (by norm_num) HasLaw.id (by norm_num)

example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℕ} {p : I}
    (hX : HasLaw X (binomial 7 p) μ) :
    μ.real {ω | infectionThreshold 7 p (1 / 100) < X ω} ≤ 1 / 100 :=
  measureReal_infectionThreshold_lt_le hX (by norm_num)

/-! ### Ambient transcripts -/

-- `⌈10 · 1/4⌉ = ⌈2.5⌉ = 3`: rounded up, not down.
example : ambientReads 10 (1 / 4) = 3 := by
  rw [ambientReads, Nat.ceil_eq_iff (by norm_num)]; norm_num

-- An exact product is not rounded further.
example : ambientReads 10 (3 / 10) = 3 := by
  rw [ambientReads, Nat.ceil_eq_iff (by norm_num)]; norm_num

example : ambientReads 10 (-1) = 0 := by
  rw [ambientReads, Nat.ceil_eq_zero]; norm_num

example : ambientReads 4 1 = 4 := by simp [ambientReads]

example : ambientReads 4 (1 / 3) ≤ 4 := ambientReads_le 4 (by norm_num)

/-! ### Sensitivity -/

theorem binomial_prob_zero (n : ℕ) : binomial n 0 = Measure.dirac 0 := by
  refine Measure.ext_of_singleton fun k => ?_
  rw [binomial_singleton, Measure.dirac_apply]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · simp [zero_pow hk.ne', Set.indicator, hk.ne]

theorem binomial_prob_one (n : ℕ) : binomial n 1 = Measure.dirac n := by
  refine Measure.ext_of_singleton fun k => ?_
  rw [binomial_singleton, Measure.dirac_apply]
  by_cases hk : k = n
  · subst hk; simp
  · by_cases hkn : k < n
    · simp [zero_pow (Nat.sub_ne_zero_of_lt hkn), Set.indicator, Ne.symm hk]
    · simp [Nat.choose_eq_zero_of_lt (by omega : n < k), Set.indicator, Ne.symm hk]

theorem sensitivity_dirac {N : ℕ} {A f : ℝ} {pCell pAmb : I} {a b : ℕ}
    (h₁ : binomial (N - ambientReads N A) pCell = Measure.dirac a)
    (h₂ : binomial (ambientReads N A) pAmb = Measure.dirac b) :
    sensitivity N A pCell pAmb f = if infectionThreshold N pAmb f < a + b then 1 else 0 := by
  rw [sensitivity, h₁, h₂, Measure.dirac_conv_dirac, measureReal_def, Measure.dirac_apply]
  split_ifs with h <;> simp [Set.indicator, h]

-- Two transcripts, none ambient (`A = 0`), all own transcripts viral: always called.
example : sensitivity 2 0 1 0 (1 / 4) = 1 := by
  have hA : ambientReads 2 0 = 0 := by simp [ambientReads]
  rw [sensitivity_dirac (a := 2) (b := 0) (by rw [hA, binomial_prob_one])
    (by rw [hA, binomial_prob_zero]),
      Set.Icc.coe_zero, threshold_prob_zero 2 (by norm_num) (by norm_num)]
  norm_num

-- Own transcripts never viral and no ambient transcripts: the count `0` does not exceed `T = 2`,
-- the threshold for `pAmb = 1`.
example : sensitivity 2 0 0 1 (1 / 4) = 0 := by
  have hA : ambientReads 2 0 = 0 := by simp [ambientReads]
  rw [sensitivity_dirac (a := 0) (b := 0) (by rw [hA, binomial_prob_zero])
    (by rw [hA, binomial_prob_one]),
      Set.Icc.coe_one, threshold_prob_one 2 (by norm_num) (by norm_num)]
  norm_num

-- `A = 1`: both transcripts are ambient and never viral, so the cell is never called, though its
-- own transcripts would always be viral.
example : sensitivity 2 1 1 0 (1 / 4) = 0 := by
  have hA : ambientReads 2 1 = 2 := by simp [ambientReads]
  rw [sensitivity_dirac (a := 0) (b := 0) (by rw [hA, binomial_prob_one])
    (by rw [hA, binomial_prob_zero]), Set.Icc.coe_zero,
    threshold_prob_zero 2 (by norm_num) (by norm_num)]
  norm_num

-- `N = 2`, `A = 3/4`: `⌈3/2⌉ = 2` ambient transcripts leave no own transcript to be viral.
example : sensitivity 2 (3 / 4) 1 0 (1 / 4) = 0 := by
  have hA : ambientReads 2 (3 / 4) = 2 := by
    rw [ambientReads, Nat.ceil_eq_iff (by norm_num)]; norm_num
  rw [sensitivity_dirac (a := 0) (b := 0) (by rw [hA, binomial_prob_one])
    (by rw [hA, binomial_prob_zero]), Set.Icc.coe_zero,
    threshold_prob_zero 2 (by norm_num) (by norm_num)]
  norm_num

-- `N = 3`, `A = 1/2`: one own and two ambient transcripts, all viral; the count `3` equals
-- `T = 3` and is not a call.
example : sensitivity 3 (1 / 2) 1 1 (1 / 4) = 0 := by
  have hA : ambientReads 3 (1 / 2) = 2 := by
    rw [ambientReads, Nat.ceil_eq_iff (by norm_num)]; norm_num
  rw [sensitivity_dirac (a := 1) (b := 2) (by rw [hA, binomial_prob_one])
    (by rw [hA, binomial_prob_one]),
      Set.Icc.coe_one, threshold_prob_one 3 (by norm_num) (by norm_num)]
  norm_num

-- `N = 3`, `A = 1/2`, own transcripts never viral, ambient ones always: the count `2` against
-- `T = 3` (the threshold uses the ambient probability `1`, not the cell's `0`).
example : sensitivity 3 (1 / 2) 0 1 (1 / 4) = 0 := by
  have hA : ambientReads 3 (1 / 2) = 2 := by
    rw [ambientReads, Nat.ceil_eq_iff (by norm_num)]; norm_num
  rw [sensitivity_dirac (a := 0) (b := 2) (by rw [hA, binomial_prob_zero])
    (by rw [hA, binomial_prob_one]),
      Set.Icc.coe_one, threshold_prob_one 3 (by norm_num) (by norm_num)]
  norm_num

-- `N = 3`, `A = 1/2`, `pCell = 1`, `pAmb = 1/2`, from the explicit convolution: one own
-- transcript (always viral) and two ambient ones (each viral with probability `1/2`) give
-- `P(1 + B₂ > 2) = P(B₂ = 2) = 1/4` against `T = 2`.
example : sensitivity 3 (1 / 2) 1 ⟨1 / 2, by norm_num, by norm_num⟩ (1 / 4) = 1 / 4 := by
  have hA : ambientReads 3 (1 / 2) = 2 := by
    rw [ambientReads, Nat.ceil_eq_iff (by norm_num)]; norm_num
  rw [sensitivity_eq_sum, hA]
  simp only [threshold_3_quarter, Set.Icc.coe_one]
  norm_num [sum_range_succ, binomPmf]

example : 0 ≤ sensitivity 3 (1 / 2) 1 1 (1 / 4) ∧ sensitivity 3 (1 / 2) 1 1 (1 / 4) ≤ 1 :=
  ⟨sensitivity_nonneg _ _ _ _ _, sensitivity_le_one _ _ _ _ _⟩

example (pCell pAmb : I) :
    sensitivity 4 (1 / 4) pCell pAmb (1 / 10) ≤ sensitivity 4 (1 / 4) pCell pAmb (1 / 5) :=
  sensitivity_mono_level (by norm_num) (by norm_num)

-- On a product of the two laws the coordinates are independent, and the probability of a call
-- is the sensitivity.
example (N : ℕ) (A f : ℝ) (pCell pAmb : I) :
    ((binomial (N - ambientReads N A) pCell).prod (binomial (ambientReads N A) pAmb)).real
      {ω | infectionThreshold N pAmb f < ω.1 + ω.2} = sensitivity N A pCell pAmb f := by
  have h₁ : HasLaw (fun ω : ℕ × ℕ => ω.1) (binomial (N - ambientReads N A) pCell)
      ((binomial (N - ambientReads N A) pCell).prod (binomial (ambientReads N A) pAmb)) :=
    ⟨measurable_fst.aemeasurable, by
      rw [show (fun ω : ℕ × ℕ => ω.1) = Prod.fst from rfl, Measure.map_fst_prod, measure_univ,
        one_smul]⟩
  have h₂ : HasLaw (fun ω : ℕ × ℕ => ω.2) (binomial (ambientReads N A) pAmb)
      ((binomial (N - ambientReads N A) pCell).prod (binomial (ambientReads N A) pAmb)) :=
    ⟨measurable_snd.aemeasurable, by
      rw [show (fun ω : ℕ × ℕ => ω.2) = Prod.snd from rfl, Measure.map_snd_prod, measure_univ,
        one_smul]⟩
  exact measureReal_lt_add_eq_sensitivity h₁ h₂ (indepFun_prod measurable_id measurable_id)

example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {B₁ B₂ : Ω → ℕ} {pCell : I}
    (h₁ : HasLaw B₁ (binomial (3 - ambientReads 3 (1 / 2)) pCell) μ)
    (h₂ : HasLaw B₂ (binomial (ambientReads 3 (1 / 2)) ⟨1 / 2, by norm_num, by norm_num⟩) μ)
    (h : IndepFun B₁ B₂ μ) :
    μ.real {ω | IsInfectedCall 3 1 (1 / 2) (1 / 4) (B₁ ω + B₂ ω)} =
      sensitivity 3 (1 / 2) pCell ⟨1 / 2, by norm_num, by norm_num⟩ (1 / 4) :=
  measureReal_isInfectedCall_add_eq_sensitivity (by norm_num) h₁ h₂ h

/-! ### Average sensitivity -/

example (N : Fin 2 → ℕ) (A : Fin 2 → ℝ) (pCell : I) (pAmb : Fin 2 → I) (f : ℝ) :
    meanSensitivity ∅ N A pCell pAmb f = 0 := by
  simp [meanSensitivity]

-- Two cells: one always called, one never; the average is `1/2`.
example : meanSensitivity univ ![2, 2] ![0, 0] 1 ![0, 1] (1 / 4) = 1 / 2 := by
  have hA : ambientReads 2 0 = 0 := by simp [ambientReads]
  have s0 : sensitivity 2 0 1 0 (1 / 4) = 1 := by
    rw [sensitivity_dirac (a := 2) (b := 0) (by rw [hA, binomial_prob_one])
      (by rw [hA, binomial_prob_zero]),
        Set.Icc.coe_zero, threshold_prob_zero 2 (by norm_num) (by norm_num)]
    norm_num
  have s1 : sensitivity 2 0 1 1 (1 / 4) = 0 := by
    rw [sensitivity_dirac (a := 2) (b := 0) (by rw [hA, binomial_prob_one])
      (by rw [hA, binomial_prob_one]),
        Set.Icc.coe_one, threshold_prob_one 2 (by norm_num) (by norm_num)]
    norm_num
  rw [meanSensitivity, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, s0, s1]
  norm_num

example (s : Finset (Fin 3)) (N : Fin 3 → ℕ) (A : Fin 3 → ℝ) (pCell : I) (pAmb : Fin 3 → I) :
    meanSensitivity s N A pCell pAmb (1 / 100) ≤ meanSensitivity s N A pCell pAmb (1 / 10) :=
  meanSensitivity_mono_level s N A pCell pAmb (by norm_num) (by norm_num)

/-! ### A fitted two-gene cell

The barcode `(2, 1)` supplies the ambient profile; the barcode `(0, 50)` is not empty.
Equal usages of the ambient and program rows reconstruct the cell `(1, 2)` exactly.
-/

namespace FittedCell

private def batch : Fin 2 → Fin 2 → ℕ := ![![2, 1], ![0, 50]]
private def cellCounts : Fin 2 → ℕ := ![1, 2]
private def programs : Fin 1 → Fin 2 → ℝ := fun _ => ![0, 4]
private noncomputable def fittedUsage : Option (Fin 1) → ℝ := fun _ => 3 / 2

example : emptyBarcodes batch univ 50 = {0} := by decide

private theorem profile : ambientProfile batch univ 50 = ![2 / 3, 1 / 3] := by
  have h₀ : ambientCount batch univ 50 0 = 2 := by decide
  have h₁ : ambientCount batch univ 50 1 = 1 := by decide
  funext j
  fin_cases j <;> rw [ambientProfile_eq_div, Fin.sum_univ_two] <;> norm_num [h₀, h₁]

private noncomputable def rowValues : Option (Fin 1) → Fin 2 → ℝ
  | none => ![2 / 3, 1 / 3]
  | some _ => ![0, 1]

private theorem fittedRows : augmentedPrograms programs (ambientProfile batch univ 50) =
    rowValues := by
  rw [profile]
  funext o j
  cases o <;> fin_cases j <;>
    norm_num [augmentedPrograms, normalizeWeightsOrZero_eq_div, programs, rowValues,
      Fin.sum_univ_two]

-- The fitted usage attains zero squared error; no nonnegative competitor can do better.
example : IsUsageFit (augmentedPrograms programs (ambientProfile batch univ 50))
    (fun j => (cellCounts j : ℝ)) fittedUsage := by
  rw [fittedRows]
  refine ⟨fun _ => by norm_num [fittedUsage], fun v _ => ?_⟩
  have h : Domains.Biology.Omics.ConsensusNMF.residual rowValues (fun j => (cellCounts j : ℝ))
      fittedUsage = 0 := by
    norm_num [Domains.Biology.Omics.ConsensusNMF.residual,
      Cslib.Bioinformatics.MutationalSignatures.ARDNMF.recon, Fin.sum_univ_two, Fintype.sum_option,
      Fintype.sum_unique, rowValues, cellCounts, fittedUsage]
  simp only [Set.mem_ofPred_eq, h]
  exact sum_nonneg fun _ _ => sq_nonneg _

private theorem depth : ∑ j, cellCounts j = 3 := by decide

private theorem fraction : ambientFraction fittedUsage = 1 / 2 := by
  norm_num [ambientFraction, normalizeWeightsOrZero_eq_div, fittedUsage, Fintype.sum_option,
    Fintype.sum_unique]

private theorem share : viralShare batch univ 50 {1} = 1 / 3 := by
  rw [viralShare, sum_singleton, profile]
  rfl

private noncomputable def pAmb : I := ⟨1 / 6, by norm_num, by norm_num⟩

private theorem fittedProb : viralShare batch univ 50 {1} * ambientFraction fittedUsage =
    (pAmb : ℝ) := by
  rw [share, fraction]
  norm_num [pAmb]

private theorem threshold : infectionThreshold 3 pAmb (1 / 216) = 2 := by
  apply (isLeast_infectionThreshold pAmb.2.1 pAmb.2.2 (by norm_num)).unique
  refine ⟨?_, ?_⟩
  · change binomTail 3 3 (1 / 6) ≤ 1 / 216
    norm_num [binomTail]
  · intro k hk
    change binomTail 3 (k + 1) (1 / 6) ≤ 1 / 216 at hk
    by_contra! h
    interval_cases k <;> norm_num [binomTail,
      show Icc 1 3 = ({1, 2, 3} : Finset ℕ) by decide,
      show Icc 2 3 = ({2, 3} : Finset ℕ) by decide, Nat.choose] at hk

-- At the fitted cutoff two viral reads are not a call, but three are.
example : ¬ IsInfectedCall (∑ j, cellCounts j) (viralShare batch univ 50 {1})
      (ambientFraction fittedUsage) (1 / 216) 2 ∧
    IsInfectedCall (∑ j, cellCounts j) (viralShare batch univ 50 {1})
      (ambientFraction fittedUsage) (1 / 216) 3 := by
  simp only [IsInfectedCall, depth, fittedProb, threshold]
  decide

example : (binomial 3 pAmb).real {y | IsInfectedCall 3 (viralShare batch univ 50 {1})
    (ambientFraction fittedUsage) (1 / 216) y} ≤ 1 / 216 :=
  measureReal_isInfectedCall_le fittedProb.symm HasLaw.id (by norm_num)

private theorem ceilCount : ambientReads 3 (ambientFraction fittedUsage) = 2 := by
  rw [fraction, ambientReads, Nat.ceil_eq_iff (by norm_num)]
  norm_num

private noncomputable def pCell : I := ⟨1 / 2, by norm_num, by norm_num⟩

-- One own trial and both ambient trials must succeed to exceed the cutoff.
example : ((binomial 1 pCell).prod (binomial 2 pAmb)).real
    {w | IsInfectedCall (∑ j, cellCounts j) (viralShare batch univ 50 {1})
      (ambientFraction fittedUsage) (1 / 216) (w.1 + w.2)} = 1 / 72 := by
  rw [depth]
  let μ₁ := binomial 1 pCell
  let μ₂ := binomial 2 pAmb
  have h₁ : HasLaw Prod.fst μ₁ (μ₁.prod μ₂) :=
    ⟨measurable_fst.aemeasurable, by rw [Measure.map_fst_prod, measure_univ, one_smul]⟩
  have h₂ : HasLaw Prod.snd μ₂ (μ₁.prod μ₂) :=
    ⟨measurable_snd.aemeasurable, by rw [Measure.map_snd_prod, measure_univ, one_smul]⟩
  calc
    _ = sensitivity 3 (ambientFraction fittedUsage) pCell pAmb (1 / 216) :=
      measureReal_isInfectedCall_add_eq_sensitivity (B₁ := Prod.fst) (B₂ := Prod.snd)
        fittedProb.symm (by simpa only [ceilCount] using h₁) (by simpa only [ceilCount] using h₂)
        (indepFun_prod measurable_id measurable_id)
    _ = 1 / 72 := by
      rw [sensitivity_eq_sum, ceilCount, threshold]
      norm_num [sum_range_succ, binomPmf, pCell, pAmb, Nat.choose]

end FittedCell

end DomainsTest.Biology.Omics.AmbientInfectionCalling
