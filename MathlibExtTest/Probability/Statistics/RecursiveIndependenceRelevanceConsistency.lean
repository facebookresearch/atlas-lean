/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.Statistics.RecursiveIndependenceRelevanceConsistency

/-! # Tests for the consistency of recursive independence testing for the relevant set -/

namespace MathlibExtTest.Probability.RecursiveIndependenceRelevanceConsistency

open MeasureTheory ProbabilityTheory MathlibExt.Probability.RecursiveIndependence

variable {V : Type*} [Fintype V] [DecidableEq V] {E : V → Type*}
  [∀ i, MeasurableSpace (E i)] [∀ i, StandardBorelSpace (E i)]
  (μ : Measure (∀ i, E i)) [IsProbabilityMeasure μ] (ν : ∀ i, Measure (E i))
  [∀ i, SigmaFinite (ν i)]

-- The hypotheses can be met for every PCWT law: tests that always decide the marginal dependence
-- correctly are consistent, and a run of the search exists for every outcome of the tests.
example (h : IsPCWT μ ν) (y : V) {Ω : Type*} [MeasurableSpace Ω] (P : ℕ → Measure Ω)
    [∀ m, IsProbabilityMeasure (P m)] :
    ∃ output : ℕ → Ω → Finset V, Filter.Tendsto
      (fun m => P m {ω | ∃ k, ¬ (k ∈ output m ω ↔ Relevant μ y k)}) Filter.atTop (nhds 0) := by
  classical
  let test : ℕ → Ω → V → V → Bool := fun _ _ i j => decide (MarginalEdge μ i j)
  choose output c run using fun m ω => exists_searchRun (test m ω) {y} (Finset.univ.erase y)
  refine ⟨output, tendsto_relevance_error μ ν h y P test output (fun m ω => ⟨_, run m ω⟩)
    fun i j => ?_⟩
  simp [test]

-- The conclusion is the convergence in probability of the output to the set of relevant
-- predictors: the probability that the output is not that set tends to zero.
example (h : IsPCWT μ ν) (y : V) {Ω : Type*} [MeasurableSpace Ω] (P : ℕ → Measure Ω)
    [∀ m, IsProbabilityMeasure (P m)] (test : ℕ → Ω → V → V → Bool) (output : ℕ → Ω → Finset V)
    (run : ∀ m ω, ∃ c, SearchRun (test m ω) {y} (Finset.univ.erase y) (output m ω) c)
    (consistent : ∀ i j, Filter.Tendsto (fun m => P m {ω |
      ¬ (test m ω i j = true ↔ MarginalEdge μ i j)}) Filter.atTop (nhds 0)) [DecidablePred
        (Relevant μ y)] :
    Filter.Tendsto (fun m => P m {ω | output m ω ≠ Finset.univ.filter (Relevant μ y)})
      Filter.atTop (nhds 0) := by
  refine (tendsto_relevance_error μ ν h y P test output run consistent).congr fun m => ?_
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq, ne_eq, Finset.ext_iff, Finset.mem_filter, Finset.mem_univ,
    true_and, not_forall]

#print axioms tendsto_relevance_error

end MathlibExtTest.Probability.RecursiveIndependenceRelevanceConsistency
