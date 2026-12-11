/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.StatisticalGenetics.GrailWeightedConnection
import Mathlib.Tactic.FinCases

/-!
# Tests for GRAIL weighted connection scoring

An eight-gene genome with a two-gene query and three seeds exercises an overlapping seed,
a connected seed and an eligible unconnected seed. The probability corollaries use multiple
continuous ranks, two hits, a positive mean and positive scores.

Source: S. Raychaudhuri, R. M. Plenge, E. J. Rossin, A. C. Y. Ng, International
Schizophrenia Consortium, S. M. Purcell, et al., "Identifying relationships among
genomic disease regions: predicting genes at pathogenic SNP associations and rare
deletions", PLoS Genetics 5 (2009), e1000534,
https://doi.org/10.1371/journal.pgen.1000534, Methods "Scoring regions for functional
relatedness" (Steps 1–4) and "Assessing gene relatedness with text-based similarity".
-/

namespace DomainsTest.Biology.GrailWeightedConnection

open MeasureTheory ProbabilityTheory
open WantedExt.Biology.GrailWeightedConnectionWanted
open scoped NNReal

private def query : Finset (Fin 8) := {6, 7}

private def seeds (s : Fin 3) : Finset (Fin 8) :=
  if s = 0 then {0} else if s = 1 then {7} else {5}

private theorem query_nonempty : query.Nonempty := by
  simp [query]

private theorem seeds_nonempty (s : Fin 3) : (seeds s).Nonempty := by
  fin_cases s <;> simp [seeds]

private def ranking (g : Fin 8) : Fin 8 ≃ Fin 8 :=
  if g = 7 then Equiv.swap 0 1 else Equiv.refl _

private noncomputable def pf : ℝ≥0 := 1 / 2

private theorem pf_pos : 0 < pf := by norm_num [pf]

private theorem pf_lt_one : pf < 1 := by norm_num [pf]

private theorem connected_eq (g : Fin 8) :
    connectedSeeds query seeds seeds_nonempty (ranking g) pf = {0} := by
  classical
  ext s
  by_cases hg : g = 7 <;> fin_cases s <;>
    norm_num [connectedSeeds, eligibleSeeds, seeds, query, ranking, hg, seedPValue, bestRank, pf,
      Equiv.swap_apply_def]

example : 0 ∈ connectedSeeds query seeds seeds_nonempty (ranking 6) pf ∧
    1 ∉ eligibleSeeds query seeds ∧ 2 ∈ eligibleSeeds query seeds ∧
    2 ∉ connectedSeeds query seeds seeds_nonempty (ranking 6) pf := by
  classical
  simp only [connected_eq]
  norm_num [eligibleSeeds, seeds, query]

example : seedPValue (ranking 6) (seeds 0) (seeds_nonempty 0) = (1 / 8 : ℝ) ∧
    seedPValue (ranking 6) (seeds 2) (seeds_nonempty 2) = (3 / 4 : ℝ) := by
  norm_num [seedPValue, bestRank, ranking, seeds]

private theorem score_pos (g : Fin 8) :
    0 < weightedCount query seeds seeds_nonempty (ranking g) pf := by
  rw [weightedCount, connected_eq]
  by_cases hg : g = 7 <;>
    norm_num [connectionWeight, seedPValue, bestRank, ranking, hg, seeds, pf] <;>
    exact Real.log_neg (by norm_num) (by norm_num)

private theorem scores_evaluated :
    weightedCount query seeds seeds_nonempty (ranking 6) pf = -Real.log (1 / 4) ∧
      weightedCount query seeds seeds_nonempty (ranking 7) pf = -Real.log (1 / 2) := by
  constructor <;> rw [weightedCount, connected_eq] <;>
    norm_num [connectionWeight, seedPValue, bestRank, ranking, seeds, pf]

example : weightedCount query seeds seeds_nonempty (ranking 7) pf <
    weightedCount query seeds seeds_nonempty (ranking 6) pf := by
  rw [scores_evaluated.1, scores_evaluated.2]
  exact neg_lt_neg (Real.log_lt_log (by norm_num) (by norm_num))

example : HasLaw (correctedUniformMinimum 2) (volume.restrict (Set.Icc (0 : ℝ) 1))
    (uniformRankLaw 2) := by
  exact (grail_weighted_connection_null 8 3 query query_nonempty seeds seeds_nonempty ranking pf
    pf_pos pf_lt_one).2.2.2.1 2

private theorem two_hits_mass : (poissonUniformNull (3 / 2)).real {ω | ω.1 = 2} =
    Real.exp (-(3 / 2 : ℝ)) * (3 / 2 : ℝ) ^ 2 / 2 := by
  have h := (grail_weighted_connection_null 8 3 query query_nonempty seeds seeds_nonempty ranking pf
    pf_pos pf_lt_one).2.2.2.2.2.1 2
  norm_num [pf] at h ⊢
  exact h

example :
    let Pk := cond (poissonUniformNull (3 / 2)) {ω | ω.1 = 2}
    iIndepFun (fun i : Fin 2 => nullWeight (1 / 2) i.val) Pk ∧
      (∀ i : Fin 2, HasLaw (nullWeight (1 / 2) i.val) (expMeasure 1) Pk) ∧
      HasLaw (nullWeightedCount (1 / 2)) (gammaMeasure 2 1) Pk := by
  have hc : 0 < poissonUniformNull (3 / 2) {ω | ω.1 = 2} := by
    have hpos : 0 < (poissonUniformNull (3 / 2)).real {ω | ω.1 = 2} := by
      rw [two_hits_mass]
      positivity
    exact (ENNReal.toReal_pos_iff.mp hpos).1
  have h := (grail_weighted_connection_null 8 3 query query_nonempty seeds seeds_nonempty ranking pf
    pf_pos pf_lt_one).2.2.2.2.2.2.1 2 (by norm_num)
  norm_num [pf] at h ⊢
  exact h hc

example : (gammaMeasure 2 1).real (Set.Ici 1) = Real.exp (-1) * 2 := by
  have h := (grail_weighted_connection_null 8 3 query query_nonempty seeds seeds_nonempty ranking pf
    pf_pos pf_lt_one).2.2.2.2.2.2.2.1 2 (by norm_num) 1 (by norm_num)
  norm_num [Finset.sum_range_succ] at h
  exact h

example : genePValue (3 / 2) (1 / 2) 1 =
    ∑' k : ℕ, Real.exp (-(3 / 2 : ℝ)) * (3 / 2 : ℝ) ^ (k + 1) / (k + 1).factorial *
      Real.exp (-1) * ∑ j ∈ Finset.range (k + 1), (1 : ℝ) ^ j / j.factorial := by
  have h := (grail_weighted_connection_null 8 3 query query_nonempty seeds seeds_nonempty ranking pf
    pf_pos pf_lt_one).2.2.2.2.2.2.2.2.1 1 (by norm_num)
  norm_num [pf] at h ⊢
  exact h

example (g : Fin 8) (hg : g ∈ query) :
    genePValue (3 / 2) pf (weightedCount query seeds seeds_nonempty (ranking g) pf) =
      ∑' k : ℕ, Real.exp (-(3 / 2 : ℝ)) * (3 / 2 : ℝ) ^ (k + 1) / (k + 1).factorial *
        Real.exp (-(weightedCount query seeds seeds_nonempty (ranking g) pf)) *
          ∑ j ∈ Finset.range (k + 1),
            (weightedCount query seeds seeds_nonempty (ranking g) pf) ^ j / j.factorial := by
  have h := (grail_weighted_connection_null 8 3 query query_nonempty seeds seeds_nonempty ranking pf
    pf_pos pf_lt_one).2.2.2.2.2.2.2.2.2.1 g hg (score_pos g)
  norm_num [pf] at h ⊢
  exact h

example : ∃ candidate ∈ query,
    ∀ g ∈ query,
      genePValue (3 / 2) pf (weightedCount query seeds seeds_nonempty (ranking candidate) pf) ≤
        genePValue (3 / 2) pf (weightedCount query seeds seeds_nonempty (ranking g) pf) := by
  obtain ⟨g, hg, hmin, _⟩ :=
    (grail_weighted_connection_null 8 3 query query_nonempty seeds seeds_nonempty ranking pf
      pf_pos pf_lt_one).2.2.2.2.2.2.2.2.2.2
  refine ⟨g, hg, ?_⟩
  norm_num [pf] at hmin ⊢
  exact hmin

example (u : ℕ → unitInterval) : nullWeightedCount (1 / 2) (0, u) = 0 := by
  simp [nullWeightedCount]

end DomainsTest.Biology.GrailWeightedConnection
