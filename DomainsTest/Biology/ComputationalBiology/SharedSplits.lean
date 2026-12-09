/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.SharedSplits

/-!
# Shared-split bounds on five leaves

The examples apply
`WantedExt.Biology.ComputationalBiology.SharedSplitsWanted.sharedSplitProportion_bounds`
to two disjoint two-leaf sides, away from the reference leaf. They check the bounds for one
and two shared splits and vanishing for three shared splits.

## Main results

* `DomainsTest.Biology.ComputationalBiology.SharedSplits.one_sharedSplit_bound`.
* `DomainsTest.Biology.ComputationalBiology.SharedSplits.two_sharedSplits_bound`.
* `DomainsTest.Biology.ComputationalBiology.SharedSplits.three_sharedSplits_zero`.
-/

public section

namespace DomainsTest.Biology.ComputationalBiology.SharedSplits

open WantedExt.Biology.ComputationalBiology.SharedSplitsWanted
open Cslib.Bioinformatics.Phylogenetics.Splits

private def fiveLeafSplits : Finset (Finset (Fin 5)) := {{1, 2}, {3, 4}}

private theorem fiveLeafSplits_compatible :
    ∀ C ∈ fiveLeafSplits, ∀ D ∈ fiveLeafSplits, Compatible C D := by
  simp only [fiveLeafSplits, Finset.mem_insert, Finset.mem_singleton,
    forall_eq_or_imp, forall_eq]
  unfold Compatible
  decide

private theorem fiveLeafSplits_nontrivial :
    ∀ C ∈ fiveLeafSplits, IsNontrivialSplit 5 C := by
  simp only [fiveLeafSplits, Finset.mem_insert, Finset.mem_singleton,
    forall_eq_or_imp, forall_eq]
  decide

private theorem fiveLeafSplits_away : ∀ C ∈ fiveLeafSplits, (0 : Fin 5) ∉ C := by
  simp only [fiveLeafSplits, Finset.mem_insert, Finset.mem_singleton,
    forall_eq_or_imp, forall_eq]
  decide

/-- `DomainsTest.Biology.ComputationalBiology.SharedSplits.one_sharedSplit_bound` checks
one shared split for the compatible two-split system on five leaves. -/
theorem one_sharedSplit_bound :
    sharedSplitProportion 5 0 {{1, 2}, {3, 4}} 1 ≤ (1 : ℝ) / 2 := by
  have h := (sharedSplitProportion_bounds 5 (by decide) 0 fiveLeafSplits
    fiveLeafSplits_compatible fiveLeafSplits_nontrivial fiveLeafSplits_away).1
    1 (by decide) (by decide)
  simpa [fiveLeafSplits] using h

/-- `DomainsTest.Biology.ComputationalBiology.SharedSplits.two_sharedSplits_bound` checks
two shared splits for the compatible two-split system on five leaves. -/
theorem two_sharedSplits_bound :
    sharedSplitProportion 5 0 {{1, 2}, {3, 4}} 2 ≤ (1 : ℝ) / 8 := by
  have h := (sharedSplitProportion_bounds 5 (by decide) 0 fiveLeafSplits
    fiveLeafSplits_compatible fiveLeafSplits_nontrivial fiveLeafSplits_away).1
    2 (by decide) (by decide)
  simpa [fiveLeafSplits] using h

/-- `DomainsTest.Biology.ComputationalBiology.SharedSplits.three_sharedSplits_zero` checks
vanishing above the cardinality of the compatible two-split system on five leaves. -/
theorem three_sharedSplits_zero :
    sharedSplitProportion 5 0 {{1, 2}, {3, 4}} 3 = 0 := by
  exact (sharedSplitProportion_bounds 5 (by decide) 0 fiveLeafSplits
    fiveLeafSplits_compatible fiveLeafSplits_nontrivial fiveLeafSplits_away).2
    3 (by decide)

end DomainsTest.Biology.ComputationalBiology.SharedSplits
