/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.BranchingSurvivalAndFixation
import Batteries.Tactic.Lint

open MeasureTheory ProbabilityTheory MathlibExt.Probability.GaltonWatson
open MathlibExt.Biology.PopulationGenetics.Selection (diploidMeanFitness)
open Domains.Biology.PopulationGenetics
open Domains.Biology.PopulationGenetics.WrightFisherViabilitySelection

namespace DomainsTest.Biology.PopulationGenetics.BranchingSurvivalAndFixation

/-- Multiplicative viabilities `(4, 2, 1)` give relative fitness two per allele copy.

Sources: Test parameters chosen here for the Wright–Fisher transition in Bürger, §5.4. -/
private abbrev w : Viabilities := ⟨4, 2, 1, by norm_num, by norm_num, by norm_num⟩

/-- The probability `2/3` of drawing the focal copy from fitness weights `2` and `1`.

Sources: Computed here from the test viabilities. -/
private noncomputable abbrev p : unitInterval := ⟨2 / 3, by constructor <;> norm_num⟩

private lemma row (j : Fin 3) : (viabilityWF 1 w).prob 1 j = (binomial 2 p).real {(j : ℕ)} := by
  fin_cases j <;> norm_num [viabilityWF_prob, transitionProb, trinomialProb, w, p,
    diploidMeanFitness, Fin.sum_univ_two, Finset.sum_range_succ, binomial_real_singleton,
    Nat.choose]

-- Matching the first generation does not transfer the branching bound: 243/308 < 4/5.
example : fixationProb 1 w 1 = 4 / 5 ∧
    (1 - extinctionProb (binomial 2 p)) /
      (1 - extinctionRate (binomial 2 p) ^ 4 * extinctionProb (binomial 2 p)) = 243 / 308 ∧
    (243 / 308 : ℝ) < fixationProb 1 w 1 := by
  have h := binomial_two_survival_bound_lt_fixation p (by norm_num [p]) (by norm_num [p]) w row
  have h₃ (k : ℕ) (hk : 3 ≤ k) : binomial 2 p {k} = 0 := by
    simp [binomial_singleton, Nat.choose_eq_zero_of_lt (show 2 < k from hk)]
  have ⟨hq, hγ⟩ := extinctionProb_extinctionRate_of_quadratic h₃
    (by norm_num [p, binomial_real_zero]) (by norm_num [p, binomial_real_zero, binomial_real_self])
  norm_num [p, binomial_real_zero, binomial_real_self] at hq hγ
  dsimp only at h
  rw [hq, hγ] at h ⊢
  norm_num at h ⊢
  exact ⟨h.1, h.2⟩

end DomainsTest.Biology.PopulationGenetics.BranchingSurvivalAndFixation

#lint only unusedArguments in Domains.Biology.PopulationGenetics.BranchingSurvivalAndFixation
