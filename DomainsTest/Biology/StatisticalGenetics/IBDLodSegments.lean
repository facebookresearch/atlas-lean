/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.StatisticalGenetics.IBDLodSegments
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests of reported intervals of IBD LOD scores

Tests of `Domains.Biology.StatisticalGenetics.IBDLodSegments.IsReportedInterval` on scores of two
and three markers. They cover the strict threshold, the expansion comparison (an expansion with a
smaller, equal or larger sum), a reported interval that is not maximal under inclusion among the
intervals above the threshold, an interval containing a marker with score `⊥`, and an expansion that
contains such a marker.

Source: [B. L. Browning and S. R. Browning, *Detecting identity by descent and estimating
genotype error rates in sequence data* (Material and Methods, "IBD LOD Score")][browning2013ibdseq]
-/

namespace DomainsTest.Biology.StatisticalGenetics.IBDLodSegments

open Domains.Biology.StatisticalGenetics.IBDLodSegments

/-- Real scores seen as `WithBot ℝ`-valued scores. -/
private def ofReal {n : ℕ} (r : Fin n → ℝ) : Fin n → WithBot ℝ := fun i => (r i : WithBot ℝ)

private theorem reported_iff {n : ℕ} (r : Fin n → ℝ) (τ : ℝ) (a b : Fin n) :
    IsReportedInterval (ofReal r) τ a b ↔
      a ≤ b ∧ τ < ∑ i ∈ Finset.Icc a b, r i ∧
        ∀ a' b' : Fin n, a' ≤ a → b ≤ b' →
          ∑ i ∈ Finset.Icc a' b', r i ≤ ∑ i ∈ Finset.Icc a b, r i :=
  isReportedInterval_coe_iff r τ a b

private theorem icc2 : Finset.Icc (0 : Fin 2) 1 = {0, 1} := by decide
private theorem icc3₀₁ : Finset.Icc (0 : Fin 3) 1 = {0, 1} := by decide
private theorem icc3₀₂ : Finset.Icc (0 : Fin 3) 2 = {0, 1, 2} := by decide

example (lod : WantedExt.Biology.SingleMarkerIBDLodWanted.Score) {n : ℕ}
    (p error : Fin n → PMF Bool)
    (g h : Fin n → WantedExt.Biology.SingleMarkerIBDLodWanted.AlleleCalls)
    (i : Fin n) : markerScores lod p error g h i = lod (p i) (error i) (g i) (h i) := rfl

/-- Scores `4, -1`: with threshold `2`, the whole interval is the only interval that is maximal
under inclusion among those above the threshold, yet the first marker alone is also reported
because expanding it lowers its sum from `4` to `3`. -/
example :
    IsReportedInterval (ofReal ![4, -1]) 2 0 0 ∧ IsReportedInterval (ofReal ![4, -1]) 2 0 1 ∧
      ¬ IsReportedInterval (ofReal ![4, -1]) 2 1 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [reported_iff]
    refine ⟨le_rfl, by norm_num, ?_⟩
    intro a' b' ha hb
    fin_cases a' <;> fin_cases b' <;> simp_all [icc2]
  · rw [reported_iff]
    refine ⟨by decide, by norm_num [icc2], ?_⟩
    intro a' b' ha hb
    fin_cases a' <;> fin_cases b' <;> simp_all [icc2]
  · rw [reported_iff]
    simp [icc2]

/-- The threshold is strict: a sum equal to the threshold is not reported. -/
example : ¬ IsReportedInterval (ofReal ![3]) 3 0 0 ∧ IsReportedInterval (ofReal ![3]) 2 0 0 := by
  constructor
  · rw [reported_iff]
    norm_num
  · rw [reported_iff]
    refine ⟨le_rfl, by norm_num, ?_⟩
    intro a' b' ha hb
    fin_cases a'
    fin_cases b'
    simp_all

/-- Ties: with scores `3, 0` and threshold `2`, expanding the first marker leaves the sum at `3`,
so both the first marker and the whole interval are reported. -/
example :
    IsReportedInterval (ofReal ![3, 0]) 2 0 0 ∧ IsReportedInterval (ofReal ![3, 0]) 2 0 1 := by
  constructor
  · rw [reported_iff]
    refine ⟨le_rfl, by norm_num, ?_⟩
    intro a' b' ha hb
    fin_cases a' <;> fin_cases b' <;> simp_all [icc2]
  · rw [reported_iff]
    refine ⟨by decide, by norm_num [icc2], ?_⟩
    intro a' b' ha hb
    fin_cases a' <;> fin_cases b' <;> simp_all [icc2]

/-- An expansion with a larger sum prevents the report: with scores `2, 3, -9` and threshold `1`,
the first marker alone is not reported (the first two markers have sum `5`), while the first two
markers are. -/
example : ¬ IsReportedInterval (ofReal ![2, 3, -9]) 1 0 0 ∧
    IsReportedInterval (ofReal ![2, 3, -9]) 1 0 1 := by
  constructor
  · rw [reported_iff]
    intro h
    have := h.2.2 0 1 le_rfl (by decide)
    norm_num [icc3₀₁] at this
  · rw [reported_iff]
    refine ⟨by decide, by norm_num [icc3₀₁], ?_⟩
    intro a' b' ha hb
    fin_cases a' <;> fin_cases b' <;> simp_all [icc3₀₁, icc3₀₂, Finset.sum_insert]

/-- Any expansion counts, not only a one-marker extension: with scores `3, -1, 4` and threshold `2`,
the last marker alone is not reported, because the whole interval has sum `6 > 4`, although
extending it by one marker lowers its sum to `3`. The whole interval is reported. -/
example : ¬ IsReportedInterval (ofReal ![3, -1, 4]) 2 2 2 ∧
    IsReportedInterval (ofReal ![3, -1, 4]) 2 0 2 := by
  constructor
  · rw [reported_iff]
    intro h
    have := h.2.2 0 2 (by decide) le_rfl
    norm_num [icc3₀₂, Finset.sum_insert] at this
  · rw [reported_iff]
    refine ⟨by decide, by norm_num [icc3₀₂, Finset.sum_insert], ?_⟩
    intro a' b' ha hb
    fin_cases a' <;> fin_cases b' <;> simp_all [icc3₀₂, Finset.sum_insert]

/-- An interval with `b < a` is never reported, although its sum, `0`, can be above the
threshold. -/
example : ¬ IsReportedInterval (ofReal ![-1, -1]) (-1 / 2) 1 0 :=
  fun h => absurd h.1 (by decide)

/-- A reported interval can have a sub-interval with a larger sum: with scores `-1, 5` and
threshold `2`, the whole interval has sum `4` and cannot be expanded, and the second marker alone
(sum `5`) is reported too. -/
example :
    IsReportedInterval (ofReal ![-1, 5]) 2 0 1 ∧ IsReportedInterval (ofReal ![-1, 5]) 2 1 1 := by
  constructor
  · rw [reported_iff]
    refine ⟨by decide, by norm_num [icc2], ?_⟩
    intro a' b' ha hb
    fin_cases a' <;> fin_cases b' <;> simp_all [icc2]
  · rw [reported_iff]
    refine ⟨le_rfl, by norm_num, ?_⟩
    intro a' b' ha hb
    fin_cases a' <;> fin_cases b' <;> simp_all [icc2]

/-- An interval containing a marker with score `⊥` is not reported, while a marker next to it
can be: expanding it into the marker with score `⊥` gives the sum `⊥`. -/
example :
    let s : Fin 2 → WithBot ℝ := ![⊥, 5]
    ¬ IsReportedInterval s 2 0 1 ∧ IsReportedInterval s 2 1 1 := by
  intro s
  refine ⟨not_isReportedInterval_of_score_eq_bot (i := 0) (by decide) rfl, ?_⟩
  refine ⟨le_rfl, ?_, ?_⟩
  · simp [intervalScore, s]
    exact_mod_cast (by norm_num : (2 : ℝ) < 5)
  · intro a' b' ha hb
    fin_cases a' <;> fin_cases b' <;> simp_all [intervalScore, icc2, s]

end DomainsTest.Biology.StatisticalGenetics.IBDLodSegments
