/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.RegionalHeterogeneity
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Checks for the regional heterogeneity index -/

public section

open Domains.Biology.CancerGenomics.RegionalHeterogeneity
open MathlibExt.Probability.Statistics.ExactTests ProbabilityTheory Finset

-- The general Clopper–Pearson theorem supplies the 95% one-sided coverage guarantee.
example (n : ℕ) (p : unitInterval) :
    19 / 20 ≤ (binomial n p).real {x | (p : ℝ) ≤ clopperPearsonUpper n x (1 / 10)} := by
  convert clopperPearsonUpper_coverage (n := n) (p := p) HasLaw.id
    (α := 1 / 10) (by norm_num) (by norm_num) using 1 <;> norm_num

private def hit : ReadCount := ⟨1, 1, by decide, le_rfl⟩

private def miss (n : ℕ) (hn : 0 < n) : ReadCount := ⟨n, 0, hn, Nat.zero_le _⟩

private lemma upper_hit : hit.upper95 = 1 := clopperPearsonUpper_self 1 (by norm_num)

private lemma upper_miss : (miss 1 (by decide)).upper95 = 19 / 20 := by
  apply clopperPearsonUpper_eq_of_binomTail_eq (by decide) (by constructor <;> norm_num)
  norm_num [miss, binomTail]

example : hit.call = .present := by simp [ReadCount.call, hit]

-- Exact inversion places the first absent zero count at depth 59, not 58.
example : (miss 59 (by decide)).call = .absent := by
  apply ((miss 59 (by decide)).call_absent_iff_of_zero rfl).2
  norm_num [miss]

example : (miss 58 (by decide)).call = .indeterminate := by
  have h : (miss 58 (by decide)).call ≠ .absent := by
    intro ha
    have := ((miss 58 (by decide)).call_absent_iff_of_zero rfl).1 ha
    norm_num [miss] at this
  simpa [ReadCount.call, miss] using h

-- Genes are rows; samples have observed columns (1,0), (0,1), (1,1).
private def panel : Panel 2 3 where
  read := ![![hit, miss 1 (by decide), hit], ![miss 1 (by decide), hit, hit]]
  two_samples := by decide
  signal j := by
    fin_cases j
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩

private lemma vaf_hit : hit.vaf = 1 := by norm_num [hit, ReadCount.vaf]

private lemma vaf_miss (n : ℕ) (hn : 0 < n) : (miss n hn).vaf = 0 := by
  simp [miss, ReadCount.vaf]

/-- Across these three samples the unordered pairs contribute respectively `1/5`, `19/10`,
and `19/10` after summing the two genes. The divisor is six, not three or twelve. -/
theorem DomainsTest.Biology.CancerGenomics.RegionalHeterogeneity.twoGeneThreeSampleIndex :
    ∃ s : Panel 2 3, s.heterogeneityIndex = 2 / 3 := by
  refine ⟨panel, ?_⟩
  have h₀ : Iio (0 : Fin 3) = ∅ := by decide
  have h₁ : Iio (1 : Fin 3) = {0} := by decide
  have h₂ : Iio (2 : Fin 3) = {0, 1} := by decide
  norm_num [Panel.heterogeneityIndex, Fin.sum_univ_two, Fin.sum_univ_three, h₀, h₁, h₂,
    Panel.distance, Panel.meanVAF, panel, upper_hit, upper_miss, vaf_hit, vaf_miss, Nat.choose]

-- Unequal depths distinguish the mean of the two proportions from their pooled proportion.
-- The second sample halves both VAFs, so the adjusted profiles still coincide.
private def concordant : Panel 2 2 where
  read := ![![⟨2, 1, by decide, by decide⟩, ⟨4, 1, by decide, by decide⟩],
    ![⟨4, 1, by decide, by decide⟩, ⟨8, 1, by decide, by decide⟩]]
  two_samples := le_rfl
  signal j := by fin_cases j <;> exact ⟨0, by decide⟩

example : concordant.meanVAF 0 = 3 / 8 ∧ concordant.meanVAF 1 = 3 / 16 := by
  norm_num [Panel.meanVAF, Fin.sum_univ_two, concordant, ReadCount.vaf]

example : concordant.heterogeneityIndex = 0 := by
  apply Panel.heterogeneityIndex_eq_zero_of_concordant
  intro i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [concordant, Panel.meanVAF, Fin.sum_univ_two, ReadCount.vaf]

end
