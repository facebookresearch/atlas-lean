/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PopulationGenetics.DriftCorrectedHaplotypeMoments

/-!
# Tests for drift-corrected haplotype moments

A normalized vector with nonzero disequilibrium and recombination exercises both
mean bounds, both recombination signs, and elapsed times two and three.

Source: J. Terhorst, C. Schlötterer and Y. S. Song, "Multi-locus analysis of genomic time
series data from experimental evolution", PLoS Genetics 11 (2015), e1005069,
https://doi.org/10.1371/journal.pgen.1005069, Equations (8)–(9), Lemma 1 and the Remark
following Corollary 2, with proofs in S1 Text.
-/

public section

namespace DomainsTest.Biology.DriftCorrectedHaplotypeMoments

open MeasureTheory ProbabilityTheory
open MathlibExt.Biology.PopulationGenetics.Linkage
open WantedExt.Biology.DriftCorrectedHaplotypeMomentsWanted

private noncomputable def initial : Frequencies
  | (true, true) => 2 / 5
  | (true, false) => 1 / 10
  | (false, true) => 1 / 5
  | (false, false) => 3 / 10

private lemma initial_nonneg (i : Bool × Bool) : 0 ≤ initial i := by
  obtain ⟨a, b⟩ := i
  cases a <;> cases b <;> norm_num [initial]

private lemma initial_sum : ∑ i, initial i = 1 := by
  rw [sum_four]
  norm_num [initial]

private def counts : Bool × Bool → ℕ
  | (true, true) => 4
  | (true, false) => 1
  | (false, true) => 2
  | (false, false) => 3

private lemma initial_reachable : generationLaw 5 (1 / 4) 1 initial initial ≠ 0 := by
  classical
  change initial ∈ (generationLaw 5 (1 / 4) 1 initial).support
  simp only [generationLaw, Function.iterate_one, PMF.pure_bind]
  unfold transition
  rw [dite_eq_left ⟨initial_nonneg, initial_sum, by norm_num, by norm_num⟩,
    PMF.mem_support_map_iff]
  refine ⟨counts, ?_, ?_⟩
  · change multinomial 10 (recombine (1 / 4) initial) _ _ counts ≠ 0
    rw [multinomial_apply, ENNReal.ofReal_ne_zero_iff]
    have hc : ∑ i, counts i = 10 := by
      simp [Fintype.sum_prod_type, counts]
    rw [multinomialReal_eq_factorial_div hc]
    apply mul_pos
    · apply div_pos
      · positivity
      · exact Finset.prod_pos fun i _ => by positivity
    · apply Finset.prod_pos
      intro i hi
      apply pow_pos
      obtain ⟨a, b⟩ := i
      cases a <;> cases b <;>
        norm_num [recombine, alleleFreqFst, alleleFreqSnd, Fintype.sum_bool, initial]
  · funext i
    obtain ⟨a, b⟩ := i
    cases a <;> cases b <;> norm_num [counts, initial]

/-- The coupling haplotype mean after two generations has the predicted bound. -/
public theorem unconditional_coupling :
    let z : Frequencies := fun
      | (true, true) => 2 / 5
      | (true, false) => 1 / 10
      | (false, true) => 1 / 5
      | (false, false) => 3 / 10
    |mean 5 (1 / 4) 2 z (true, true) - 141 / 400| ≤ 1 / 160 := by
  change |mean 5 (1 / 4) 2 initial (true, true) - 141 / 400| ≤ 1 / 160
  have h := (driftCorrectedHaplotypeMoments 5 (by norm_num) (1 / 4)
    (by norm_num) (by norm_num) initial initial_nonneg initial_sum).1 2 (true, true)
  norm_num [driftCorrectedMean, remainderBound, epsilon, linkageDiseq, initial] at h
  exact h

/-- The repulsion haplotype mean after three generations includes the cubic remainder. -/
public theorem unconditional_repulsion :
    let z : Frequencies := fun
      | (true, true) => 2 / 5
      | (true, false) => 1 / 10
      | (false, true) => 1 / 5
      | (false, false) => 3 / 10
    |mean 5 (1 / 4) 3 z (true, false) - 67 / 400| ≤ 19 / 1000 := by
  change |mean 5 (1 / 4) 3 initial (true, false) - 67 / 400| ≤ 19 / 1000
  have h := (driftCorrectedHaplotypeMoments 5 (by norm_num) (1 / 4)
    (by norm_num) (by norm_num) initial initial_nonneg initial_sum).1 3 (true, false)
  norm_num [driftCorrectedMean, remainderBound, epsilon, linkageDiseq, initial] at h
  exact h

/-- The restarted repulsion mean is bounded at a positive-probability generation-one state. -/
public theorem conditional_repulsion :
    let z : Frequencies := fun
      | (true, true) => 2 / 5
      | (true, false) => 1 / 10
      | (false, true) => 1 / 5
      | (false, false) => 3 / 10
    |conditionalMean 5 (1 / 4) 1 2 z z (false, true) - 99 / 400| ≤
    1 / 160 := by
  change |conditionalMean 5 (1 / 4) 1 2 initial initial (false, true) - 99 / 400| ≤
    1 / 160
  have h := (driftCorrectedHaplotypeMoments 5 (by norm_num) (1 / 4)
    (by norm_num) (by norm_num) initial initial_nonneg initial_sum).2
      1 2 (false, true) initial initial_reachable
  norm_num [driftCorrectedMean, remainderBound, epsilon, linkageDiseq, initial] at h
  exact h

/-- The restarted coupling mean at elapsed time three includes the cubic remainder. -/
public theorem conditional_coupling :
    let z : Frequencies := fun
      | (true, true) => 2 / 5
      | (true, false) => 1 / 10
      | (false, true) => 1 / 5
      | (false, false) => 3 / 10
    |conditionalMean 5 (1 / 4) 1 3 z z (false, false) - 93 / 400| ≤
    19 / 1000 := by
  change |conditionalMean 5 (1 / 4) 1 3 initial initial (false, false) - 93 / 400| ≤
    19 / 1000
  have h := (driftCorrectedHaplotypeMoments 5 (by norm_num) (1 / 4)
    (by norm_num) (by norm_num) initial initial_nonneg initial_sum).2
      1 3 (false, false) initial initial_reachable
  norm_num [driftCorrectedMean, remainderBound, epsilon, linkageDiseq, initial] at h
  exact h

end DomainsTest.Biology.DriftCorrectedHaplotypeMoments
