/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Fin

namespace WantedExt.Chemistry.TopKAggregatedScoreWanted

open scoped BigOperators

/-- The GuacaMol goal-directed benchmark averages the top-1, top-10 and top-100 means
of a decreasing vector of one hundred scores in `[0, 1]`, with index `0` the best score.
The three means belong to `[0, 1]` and decrease with the cutoff. Their aggregate belongs
to `[0, 1]`, is at most the best score, and equals one exactly when every score is one.
These conclusions concern the score formula, without a generator-performance assumption.

The vector records the hundred best scores from at least one hundred proposals under a
fixed scoring function. Short lists are outside the statement; no padding, sorting or
deduplication operation is specified. Other task-specific cutoffs are outside this instance.

Source: Nathan Brown, Marco Fiscato, Marwin H. S. Segler and Alain C. Vaucher,
*GuacaMol: Benchmarking Models for de Novo Molecular Design*, Journal of Chemical
Information and Modeling 59 (2019), 1096–1108, Appendix, goal-directed implementation
details. DOI: https://doi.org/10.1021/acs.jcim.8b00839; arXiv:1811.09621v2.
-/
public theorem_wanted top_k_aggregated_goal_directed_score
    (s : Fin 100 → ℝ) (h_sorted : Antitone s)
    (h_range : ∀ i : Fin 100, s i ∈ Set.Icc 0 1) :
    let m10 : ℝ := (∑ i : Fin 10, s (i.castLE (by decide))) / 10
    let m100 : ℝ := (∑ i : Fin 100, s i) / 100
    let S : ℝ := (s 0 + m10 + m100) / 3
    s 0 ∈ Set.Icc 0 1 ∧
      m10 ∈ Set.Icc 0 1 ∧
      m100 ∈ Set.Icc 0 1 ∧
      m100 ≤ m10 ∧ m10 ≤ s 0 ∧
      S ∈ Set.Icc 0 1 ∧ S ≤ s 0 ∧
      (S = 1 ↔ ∀ i : Fin 100, s i = 1)

end WantedExt.Chemistry.TopKAggregatedScoreWanted
