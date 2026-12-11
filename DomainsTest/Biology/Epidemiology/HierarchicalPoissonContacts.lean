/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Epidemiology.HierarchicalPoissonContacts
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Tests of hierarchical Poisson survey contacts

A three-by-three age grid with two participants of sociabilities two and three,
location rates two, three, five and seven, positive household counts and backgrounds,
and absent and attending participants exercises the contact law and its prior.
A separate zero-background instance checks division by zero.

Source: K. Prem, A. R. Cook and M. Jit, "Projecting social contact matrices in 152
countries using contact surveys and demographic data", PLoS Computational Biology
13(9) (2017), e1005697, Materials and methods, "Hierarchical model of POLYMOD contact
data", Eq. (1), and Results, "Contact patterns at home".
https://doi.org/10.1371/journal.pcbi.1005697.
-/

public section

namespace DomainsTest.Biology.HierarchicalPoissonContacts

open WantedExt.Biology.HierarchicalPoissonContactsWanted
open MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

private def rate : ContactLocation → ℝ≥0
  | .home => 2
  | .work => 3
  | .school => 5
  | .other => 7

private def ages (i : Fin 2) : Fin 3 := if i = 0 then 1 else 2

private def sociability (i : Fin 2) : ℝ≥0 := if i = 0 then 2 else 3

private def household (i : Fin 2) (α : Fin 3) : ℕ := i.val + α.val + 1

private lemma sociability_pos (i : Fin 2) : 0 < sociability i := by
  unfold sociability
  split <;> norm_num

private lemma rate_pos (L : ContactLocation) (c : Fin 3 × Fin 3) :
    0 < (fun _ : Fin 3 × Fin 3 => rate L) c := by
  cases L <;> norm_num [rate]

private lemma prior (L : ContactLocation) (c : Fin 3 × Fin 3) :
    Real.log (rate L : ℝ) =
      (∑ _d ∈ ageCellNeighborhood c, Real.log (rate L : ℝ)) /
        (ageCellNeighborhood c).card := by
  classical
  have hmem : c ∈ ageCellNeighborhood c := by simp [ageCellNeighborhood]
  have hcard : ((ageCellNeighborhood c).card : ℝ) ≠ 0 :=
    ne_of_gt (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨c, hmem⟩))
  simp [Finset.sum_const, nsmul_eq_mul, hcard]

example : ∃ P : Measure ((Fin 2 × Fin 3 × ContactLocation) → ℕ),
    IsProbabilityMeasure P ∧ iIndepFun (fun j x => x j) P ∧
    HasLaw (fun x => x (0, 1, .home)) (poissonMeasure 12) P ∧
    HasLaw (fun x => x (1, 1, .school)) (poissonMeasure 60) P ∧
    (∀ j, Integrable (fun x => (x j : ℝ)) P) ∧
    (∫ x, (x (0, 1, .home) : ℝ) ∂P) = 12 ∧
    (∫ x, (x (0, 1, .work) : ℝ) ∂P) = 12 ∧
    (∫ x, (x (0, 1, .school) : ℝ) ∂P) = 30 ∧
    (∫ x, (x (0, 1, .other) : ℝ) ∂P) = 14 ∧
    (∫ x, (x (1, 1, .home) : ℝ) ∂P) = 24 ∧
    (∫ x, (x (1, 1, .work) : ℝ) ∂P) = 27 ∧
    (∫ x, (x (1, 1, .school) : ℝ) ∂P) = 60 ∧
    (∫ x, (x (1, 1, .other) : ℝ) ∂P) = 21 := by
  obtain ⟨P, hp, hi, hl, hm, _hh, _ha, _hr, _hg, _hn⟩ :=
    hierarchical_poisson_contacts 3 2 (by norm_num) ages sociability
    sociability_pos household (fun i => i) (fun i => i) 1 2 3
    (fun L _ => rate L) rate_pos (fun L _ => Real.log (rate L : ℝ)) prior
  refine ⟨P, hp, hi, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · convert hl 0 1 .home using 1
    norm_num [contactMean, contactExposure, sociability, household, rate]
  · convert hl 1 1 .school using 1
    norm_num [contactMean, contactExposure, sociability, household, rate]
  · rintro ⟨i, α, L⟩
    exact (hm i α L).1
  · convert (hm 0 1 .home).2 using 1
    norm_num [contactMean, contactExposure, sociability, household, rate]
  · convert (hm 0 1 .work).2 using 1
    norm_num [contactMean, contactExposure, sociability, household, rate]
  · convert (hm 0 1 .school).2 using 1
    norm_num [contactMean, contactExposure, sociability, household, rate]
  · convert (hm 0 1 .other).2 using 1
    norm_num [contactMean, contactExposure, sociability, household, rate]
  · convert (hm 1 1 .home).2 using 1
    norm_num [contactMean, contactExposure, sociability, household, rate]
  · convert (hm 1 1 .work).2 using 1
    norm_num [contactMean, contactExposure, sociability, household, rate]
  · convert (hm 1 1 .school).2 using 1
    norm_num [contactMean, contactExposure, sociability, household, rate]
  · convert (hm 1 1 .other).2 using 1
    norm_num [contactMean, contactExposure, sociability, household, rate]

example : (∫ k : ℕ, (k : ℝ) ∂poissonMeasure
    (contactMean 3 rate 4 1 1 1 2 3 .home)) = 24 + 6 := by
  obtain ⟨_P, _hp, _hi, _hl, _hm, hh, _ha, _hr, _hg, _hn⟩ :=
    hierarchical_poisson_contacts 3 2 (by norm_num) ages sociability
    sociability_pos household (fun i => i) (fun i => i) 1 2 3
    (fun L _ => rate L) rate_pos (fun L _ => Real.log (rate L : ℝ)) prior
  convert hh 1 1 4 using 1 <;>
    norm_num [sociability, rate, contactMean, contactExposure]

example : ∃ P : Measure ((Fin 2 × Fin 3 × ContactLocation) → ℕ),
    (∫ x, (x (0, 1, .work) : ℝ) ∂P) = 2 * 3 * 2 ∧
    (∫ x, (x (0, 1, .school) : ℝ) ∂P) = 2 * 5 * 3 := by
  obtain ⟨P, _hp, _hi, _hl, _hm, _hh, ha, _hr, _hg, _hn⟩ :=
    hierarchical_poisson_contacts 3 2 (by norm_num) ages sociability
    sociability_pos household (fun i => i) (fun i => i) 1 2 3
    (fun L _ => rate L) rate_pos (fun L _ => Real.log (rate L : ℝ)) prior
  exact ⟨P, by simpa [sociability, rate] using ha 0 1 rfl rfl⟩

example (i : Fin 2) :
    (contactMean (sociability i) rate (household i 1) i i 1 2 3 .work : ℝ) /
      (contactMean (sociability i) rate (household i 2) i i 1 2 3 .other : ℝ) =
    (contactMean 1 rate (household i 1) i i 1 2 3 .work : ℝ) /
      (contactMean 1 rate (household i 2) i i 1 2 3 .other : ℝ) := by
  obtain ⟨_P, _hp, _hi, _hl, _hm, _hh, _ha, hr, _hg, _hn⟩ :=
    hierarchical_poisson_contacts 3 2 (by norm_num) ages sociability
    sociability_pos household (fun i => i) (fun i => i) 1 2 3
    (fun L _ => rate L) rate_pos (fun L _ => Real.log (rate L : ℝ)) prior
  exact hr i 1 2 .work .other

example : (contactMean 2 rate 2 0 0 1 2 3 .home : ℝ) /
    (contactMean 2 rate 3 0 0 1 2 3 .other : ℝ) = 6 / 7 ∧
    (contactMean 3 rate 3 1 1 1 2 3 .work : ℝ) /
      (contactMean 3 rate 4 1 1 1 2 3 .other : ℝ) = 9 / 7 := by
  norm_num [contactMean, contactExposure, rate]

example : ∃ P : Measure ((Fin 2 × Fin 3 × ContactLocation) → ℕ),
    HasLaw (fun x => x (0, 1, .work)) (poissonMeasure 0) P ∧
    (∫ x, (x (0, 1, .work) : ℝ) ∂P) = 0 ∧
    (contactMean 2 rate 2 0 0 1 0 3 .home : ℝ) /
      (contactMean 2 rate 3 0 0 1 0 3 .work : ℝ) =
    (contactMean 1 rate 2 0 0 1 0 3 .home : ℝ) /
      (contactMean 1 rate 3 0 0 1 0 3 .work : ℝ) := by
  obtain ⟨P, _hp, _hi, hl, hm, _hh, _ha, hr, _hg, _hn⟩ :=
    hierarchical_poisson_contacts 3 2 (by norm_num) ages sociability sociability_pos
      household (fun i => i) (fun i => i) 1 0 3
      (fun L _ => rate L) rate_pos (fun L _ => Real.log (rate L : ℝ)) prior
  refine ⟨P, ?_, ?_, ?_⟩
  · simpa [contactMean, contactExposure] using hl 0 1 .work
  · simpa [contactMean, contactExposure] using (hm 0 1 .work).2
  · simpa [sociability, household] using hr 0 1 2 .home .work

example : (ageCellNeighborhood ((0, 0) : Fin 3 × Fin 3)).card = 3 ∧
    (ageCellNeighborhood ((0, 1) : Fin 3 × Fin 3)).card = 4 ∧
    (ageCellNeighborhood ((1, 1) : Fin 3 × Fin 3)).card = 5 := by
  classical
  have corner : ageCellNeighborhood ((0, 0) : Fin 3 × Fin 3) =
      {(0, 0), (0, 1), (1, 0)} := by
    ext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> norm_num [ageCellNeighborhood, ageCellAdjacent]
  have edge : ageCellNeighborhood ((0, 1) : Fin 3 × Fin 3) =
      {(0, 1), (0, 0), (0, 2), (1, 1)} := by
    ext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> norm_num [ageCellNeighborhood, ageCellAdjacent]
  have interior : ageCellNeighborhood ((1, 1) : Fin 3 × Fin 3) =
      {(1, 1), (0, 1), (2, 1), (1, 0), (1, 2)} := by
    ext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> norm_num [ageCellNeighborhood, ageCellAdjacent]
  norm_num [corner, edge, interior]

example : ageCellAdjacent ((1, 1) : Fin 3 × Fin 3) (2, 1) ∧
    ageCellAdjacent ((1, 1) : Fin 3 × Fin 3) (1, 2) ∧
    ¬ ageCellAdjacent ((0, 0) : Fin 3 × Fin 3) (1, 1) ∧
    ¬ ageCellAdjacent ((0, 1) : Fin 3 × Fin 3) (2, 1) ∧
    ¬ ageCellAdjacent ((1, 0) : Fin 3 × Fin 3) (1, 2) := by
  norm_num [ageCellAdjacent]

example (c : Fin 3 × Fin 3) : c ∈ ageCellNeighborhood c ∧
    1 ≤ (ageCellNeighborhood c).card ∧ (ageCellNeighborhood c).card ≤ 5 := by
  obtain ⟨_P, _hp, _hi, _hl, _hm, _hh, _ha, _hr, hg, _hn⟩ :=
    hierarchical_poisson_contacts 3 2 (by norm_num) ages sociability
    sociability_pos household (fun i => i) (fun i => i) 1 2 3
    (fun L _ => rate L) rate_pos (fun L _ => Real.log (rate L : ℝ)) prior
  exact hg c

example (L : ContactLocation) (c d : Fin 3 × Fin 3)
    (h : (c = (1, 1) ∧ d = (2, 1)) ∨ (c = (2, 1) ∧ d = (1, 1)) ∨
      (c = (1, 1) ∧ d = (1, 2)) ∨ (c = (1, 2) ∧ d = (1, 1))) :
    c ∈ ageCellNeighborhood d ∧ d ∈ ageCellNeighborhood c ∧
    ∀ e ∈ ({c, d} : Finset (Fin 3 × Fin 3)),
      0 < (1 / ((ageCellNeighborhood e).card : ℝ)) ∧
      Real.log (rate L : ℝ) =
        (Real.log (rate L : ℝ) + Real.log (rate L : ℝ) +
          ∑ _q ∈ ((ageCellNeighborhood e).erase c).erase d, Real.log (rate L : ℝ)) /
            (ageCellNeighborhood e).card := by
  classical
  obtain ⟨_P, _hp, _hi, _hl, _hm, _hh, _ha, _hr, _hg, hn⟩ :=
    hierarchical_poisson_contacts 3 2 (by norm_num) ages sociability
    sociability_pos household (fun i => i) (fun i => i) 1 2 3
    (fun L _ => rate L) rate_pos (fun L _ => Real.log (rate L : ℝ)) prior
  apply hn L c d
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num [ageCellAdjacent]

end DomainsTest.Biology.HierarchicalPoissonContacts
