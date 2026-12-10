/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.FuzzyConflictGraph
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-!
# Tests for the rational fuzzy conflict graph

Four fragments over four SNPs, `000-`, `111-`, `010-`, and `---1`, each have nonempty
coverage. The tests apply the range bounds to an intermediate distance, the pivot to disjoint
nonempty coverage, the random-cut identity to all sixteen cuts, and the upper bound to every
cut, including a concrete cut of strictly smaller weight than the total.

Sources: S. Mazrouee and W. Wang, "FastHap: fast and accurate single individual
haplotype reconstruction using fuzzy conflict graphs", Bioinformatics 30(17)
(2014) i371–i378, https://doi.org/10.1093/bioinformatics/btu442, PMCID PMC4147895,
Sections 2.2–2.4, Eq. (1)–(3) and Definitions 1–3.
-/

@[expose] public section

namespace DomainsTest.Biology.FuzzyConflictGraph

open WantedExt.Biology.FuzzyConflictGraphWanted

private def rows (i j : Fin 4) : Option Bool :=
  if i = 3 then if j = 3 then some true else none
  else if j = 3 then none else some (i == 1 || (i == 2 && j == 1))

private theorem coverage : ∀ i, ∃ j, (rows i j).isSome := by decide

example : fragDist rows 0 1 = 1 ∧ fragDist rows 0 2 = 1 / 3 ∧
    0 ≤ fragDist rows 0 2 ∧ fragDist rows 0 2 ≤ 1 := by
  refine ⟨?_, ?_, (fragDist_range_pivot_randomCut rows coverage).1 0 2⟩
  · norm_num [fragDist, covered, rows, otimes, Fin.univ_succ,
      Finset.filter_insert, Finset.filter_singleton]
  · norm_num [fragDist, covered, rows, otimes, Fin.univ_succ,
      Finset.filter_insert, Finset.filter_singleton]

example : fragDist rows 0 3 = 1 / 2 := by
  exact (fragDist_range_pivot_randomCut rows coverage).2.1 0 3 (by decide)

private theorem total : totalWeight rows = 7 / 2 := by
  norm_num [totalWeight, fragDist, covered, rows, otimes, Fin.sum_univ_four,
    Fin.univ_succ, Finset.filter_insert, Finset.filter_singleton]

example : (∑ c : Fin 4 → Bool, cutWeight rows c) = 28 ∧
    (∑ c : Fin 4 → Bool, cutWeight rows c) / 16 = 7 / 4 := by
  have h := (fragDist_range_pivot_randomCut rows coverage).2.2.1
  rw [total] at h
  norm_num at h
  constructor <;> linarith only [h]

private def chosenCut (i : Fin 4) : Bool := i == 1

example : cutWeight rows chosenCut = 13 / 6 ∧ cutWeight rows chosenCut < 7 / 2 ∧
    ∀ c : Fin 4 → Bool, cutWeight rows c ≤ 7 / 2 := by
  have hw : cutWeight rows chosenCut = 13 / 6 := by
    norm_num [cutWeight, fragDist, covered, rows, otimes, chosenCut,
      Fin.sum_univ_four, Fin.univ_succ, Finset.filter_insert, Finset.filter_singleton]
  refine ⟨hw, ?_, ?_⟩
  · rw [hw]
    norm_num
  · intro c
    simpa only [total] using (fragDist_range_pivot_randomCut rows coverage).2.2.2 c

end DomainsTest.Biology.FuzzyConflictGraph
