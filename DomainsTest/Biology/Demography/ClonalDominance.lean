/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Demography.ClonalDominance.Limits
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-! # Distinguishing fixtures for the clonal count and diversity conventions -/

open MeasureTheory Set Domains.Biology.Demography.ClonalDominance
open scoped ENNReal

private noncomputable def parameters : CloneParameters :=
  ⟨3 / 4, by norm_num, ⟨Measure.dirac 2, Measure.dirac.isProbabilityMeasure⟩,
    Measure.dirac_apply_of_mem (by norm_num)⟩

-- At probability 3/4 the PGF is quadratic and the smallest fixed point is 1/3, not 1.
example : MathlibExt.Probability.pgf id (offspring parameters) 2 = 13 / 4 ∧
    extinctionProbability parameters.divide = 1 / 3 ∧ extinctionProbability 0 = 1 := by
  rw [offspring_pgf]
  norm_num [parameters, extinctionProbability]

-- A positive exponential lifetime rate gives finite Laplace domain; the root is 2, not 3.
example : 2 * (3 / 4 : ℝ) *
    (∫ x in Ioi 0, Real.exp (-2 * x) * (4 * Real.exp (-4 * x))) = 1 := by
  exact ((exponential_growth_root (p := 3 / 4) (lam := 4) (a := 2)
    (by norm_num) (by norm_num)).mpr (by norm_num)).2

private noncomputable def tree : Genealogy :=
  ⟨fun v => if v = [] then 1 else 2, fun v => if v = [] then 2 else 0⟩

-- At a division time the children are counted but the parent is not; nondividing
-- children do not produce potential grandchildren at their own lifetime endpoint.
example : [false] ∈ liveCells tree 1 ∧ [] ∉ liveCells tree 1 ∧
    [false, true] ∉ liveCells tree 3 := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro j hj
      have h : j = 0 := by simpa using hj
      subst j
      norm_num [tree]
    · norm_num [birthAge, tree]
    · norm_num [birthAge, tree]
  · intro h
    have hh := h.2.2
    norm_num [birthAge, tree] at hh
  · intro h
    have hh := h.1 1 (by decide)
    norm_num [tree] at hh

private noncomputable def census : Repertoire where
  arrivals t := if t < 1 then 1 else 2
  arrivalTime
    | 0 => 0
    | 1 => 1
    | _ => ⊤
  cloneSize
    | 0 => fun t => if t < 1 then 2 else if t < 2 then 4 else 0
    | 1 => fun t => if t < 1 then 4 else 9
    | _ => fun _ => 17

-- Founder 1 is age zero at the later observation, not age one. Before then it is absent.
example : count census 0 1 = 0 ∧ count census 1 1 = 4 ∧ total census 1 = 8 ∧
    share census 1 1 = 1 / 2 := by
  norm_num [census, count, total, share, Finset.sum_range_succ]

-- Both equally sized present founders dominate in the sense of the source's weak comparison.
example : Dominates census 1 0 ∧ Dominates census 1 1 ∧ ¬ Dominates census 0 1 := by
  constructor
  · refine ⟨by norm_num [census], ?_⟩
    intro j hj
    have hj' : j < 2 := by simpa [census] using hj
    interval_cases j <;> norm_num [count, census]
  constructor
  · refine ⟨by norm_num [census], ?_⟩
    intro j hj
    have hj' : j < 2 := by simpa [census] using hj
    interval_cases j <;> norm_num [count, census]
  · intro h
    have hh := h.1
    norm_num [count, census] at hh

-- Simpson is concentration, Bray–Curtis compares raw counts on the earlier cohort, and
-- the Bhattacharyya overlap uses a square root. The later founder changes both normalizers.
example : simpson census 1 = 1 / 2 ∧ brayCurtis census 0 1 = 1 / 5 ∧
    bhattacharyya census 0 1 = Real.sqrt (1 / 2) ∧ similarity census 0 1 = 3 / 4 := by
  norm_num [simpson, brayCurtis, bhattacharyya, similarity, count, census, share, total,
    Finset.sum_range_succ]

-- Hellinger takes the square root after subtracting the overlap from one.
example : hellinger census 0 1 = Real.sqrt (1 - Real.sqrt (1 / 2)) := by
  norm_num [hellinger, bhattacharyya, count, census, share, total, Finset.sum_range_succ]

-- At observation two founder zero has died, although it still counts as an arrival.
example : livingClones census 2 = {1} ∧ jaccard census 1 2 = 1 / 2 := by
  have hRange : Finset.range 2 = ({0, 1} : Finset ℕ) := by decide
  have h1 : livingClones census 1 = {0, 1} := by
    unfold livingClones
    rw [show census.arrivals 1 = 2 by norm_num [census], hRange]
    norm_num [Finset.filter_insert, Finset.filter_singleton, count, census]
  have h2 : livingClones census 2 = {1} := by
    unfold livingClones
    rw [show census.arrivals 2 = 2 by norm_num [census], hRange]
    norm_num [Finset.filter_insert, count, census]
  refine ⟨h2, ?_⟩
  rw [jaccard, h1, h2]
  norm_num

-- A never-arriving founder has zero discounted weight, not the weight of a founder at zero.
example : discount 2 (3 : ℝ≥0∞) = Real.exp (-6) ∧ discount 2 ⊤ = 0 := by
  norm_num [discount]

private noncomputable def emptyCensus : Repertoire :=
  ⟨fun _ => 0, fun _ => ⊤, fun _ _ => 17⟩

-- Potential ages and counts do not introduce a founder into an empty census. The Jaccard
-- extension is zero on two empty living sets, not the value of the raw quotient formula.
example (k : ℕ) : total emptyCensus 0 = 0 ∧ share emptyCensus 0 k = 0 ∧
    simpson emptyCensus 0 = 0 ∧ ¬ Dominates emptyCensus 0 k ∧
    livingClones emptyCensus 0 = ∅ ∧ jaccard emptyCensus 0 1 = 0 := by
  have hl (t : ℝ) : livingClones emptyCensus t = ∅ := by
    ext j
    unfold livingClones
    rw [Finset.mem_filter]
    simp [emptyCensus]
  rw [jaccard, hl 0, hl 1]
  simp [emptyCensus, total, share, simpson, Dominates]

-- Empty compositions take totalized values; they are not probability profiles.
example : brayCurtis emptyCensus 0 1 = 0 ∧ bhattacharyya emptyCensus 0 1 = 0 ∧
    hellinger emptyCensus 0 1 = 1 ∧ similarity emptyCensus 0 1 = 1 := by
  simp [emptyCensus, total, brayCurtis, bhattacharyya, hellinger, similarity]
