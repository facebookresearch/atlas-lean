/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.MarkovChain.RandomTargetLaw
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Equal means need not be equal target-time laws -/

noncomputable section
open MeasureTheory ProbabilityTheory Finset StochasticMatrix
open MathlibExt.Probability.FiniteMarkovChain MathlibExt.Probability.RandomTargetLaw
open MathlibExt.Probability.MarkovChainConstruction (markovChainMeasure)
open scoped ENNReal
namespace MathlibExtTest.RandomTargetLaw

private def U : Distribution 2 := ⟨fun _ ↦ 1 / 3, by intros; norm_num, by norm_num⟩
private def line : StochasticMatrix 2 where
  prob := ![![1 / 2, 1 / 2, 0], ![1 / 2, 0, 1 / 2], ![0, 1 / 2, 1 / 2]]
  nonneg i j := by fin_cases i <;> fin_cases j <;> norm_num
  row_sum i := by fin_cases i <;> norm_num [Fin.sum_univ_succ]
private lemma irr : line.IsIrreducible := by
  intro x y; refine ⟨4, by decide, ?_⟩
  fin_cases x <;> fin_cases y <;> norm_num [matPow, line, Fin.sum_univ_succ]
private lemma stat : line.IsStationary U := by
  intro y; fin_cases y <;> norm_num [U, line, Fin.sum_univ_succ]
private def sol : Fin 3 → Fin 3 → ℝ := ![![0, 2, 6], ![4, 0, 4], ![6, 2, 0]]
private abbrev T (y : Fin 3) := hittingAfter (fun t (z : ℕ → Fin 3) ↦ z t) {y} 0
private abbrev L (x : Fin 3) := markovChainMeasure (finiteChainKernel line) (Measure.dirac x)
private lemma exactHit (x y : Fin 3) :
    (∫⁻ z, ENat.toENNReal (T y z) ∂L x) = ENNReal.ofReal (sol x y) := by
  have h (i : Fin 3) : ∀ᵐ z ∂L i, T y z < ⊤ := by
    apply ae_hittingAfter_lt_top; intro j _; obtain ⟨k, _, p⟩ := irr j y
    rw [← measureReal_eval_eq_matPow] at p
    apply lt_of_lt_of_le (ENNReal.toReal_pos_iff.mp p).1; apply measure_mono; intro z eq
    exact (hittingAfter_coord_lt_top_iff ..).mpr ⟨k, eq⟩
  have s := lintegral_hittingAfter_unique line {y} h
  have e := s.2.2.2 (fun i ↦ sol i y)
    (by intro i hi; fin_cases i <;> fin_cases y <;>
      norm_num [sol, line, Fin.sum_univ_succ] at *)
    (by intro i hi; change i = y at hi; subst i; fin_cases y <;> rfl)
  have eq := congrFun e x; rw [← eq.symm]; exact (ENNReal.ofReal_toReal (s.1 x).ne).symm

-- The two ends hold with probability one half; the middle never holds. Their
-- one-step masses already differ, although every starting mean is 8/3.
example (x : Fin 3) : (∫⁻ t, ENat.toENNReal t ∂targetLaw line U x) = 8 / 3 ∧
    mass line U 1 0 = 1 / 6 ∧ mass line U 1 1 = 1 / 3 ∧
      targetLaw line U 0 ≠ targetLaw line U 1 := by
  have a : mass line U 1 0 = 1 / 6 := by rw [mass_one]; norm_num [line, U, Fin.sum_univ_succ]
  have b : mass line U 1 1 = 1 / 3 := by rw [mass_one]; norm_num [line, U, Fin.sum_univ_succ]
  refine ⟨?_, a, b, ?_⟩
  · rw [mean_eq line U irr stat x 0, mean_mixture]
    change ∑ y, ENNReal.ofReal (U.val y) * (∫⁻ z, ENat.toENNReal (T y z) ∂L 0) = _
    simp_rw [exactHit]; norm_num [Fin.sum_univ_succ, U, sol, ENNReal.ofReal_div_of_pos]
    rw [← mul_add]; norm_num [div_eq_mul_inv, mul_comm]
  · intro e; have h : mass line U 1 0 = mass line U 1 1 :=
      congrArg (fun μ : Measure (WithTop ℕ) ↦ μ.real {(1 : WithTop ℕ)}) e
    rw [a, b] at h; norm_num at h

-- A directed three-cycle is periodic and not reversible. Every diagonal agrees
-- through time two; the matrix certificate identifies the full laws.
private def cycle : StochasticMatrix 2 where
  prob := ![![0, 1, 0], ![0, 0, 1], ![1, 0, 0]]
  nonneg i j := by fin_cases i <;> fin_cases j <;> norm_num
  row_sum i := by fin_cases i <;> norm_num [Fin.sum_univ_succ]
example : (∀ x y, targetLaw cycle U x = targetLaw cycle U y) ∧
    ¬ cycle.DetailedBalance U ∧ returnMass cycle 2 0 = 1 := by
  refine ⟨matrix_certificate cycle U |>.mpr ⟨by intro; norm_num [U], ?_⟩, ?_, ?_⟩
  · intro t ht x y
    interval_cases t <;> fin_cases x <;> fin_cases y <;> norm_num [matPow, cycle, Fin.sum_univ_succ]
  · intro e; have h := e 0 1; norm_num [U, cycle] at h
  · have e := renewal cycle 2 0
    norm_num [matPow, cycle, Fin.sum_univ_succ, sum_range_succ] at e; exact e.symm

-- Half a permutation step (one 2-cycle and one 3-cycle), half a uniform refresh.
-- Every row has the same holding probability and every entry is positive. The two
-- kinds of vertex first differ at the second return probability, not at the first.
private def permStep : Fin 5 → Fin 5 := ![1, 0, 3, 4, 2]
private def refresh : StochasticMatrix 4 where
  prob x y := (if permStep x = y then 1 / 2 else 0) + 1 / 10
  nonneg i j := by split_ifs <;> norm_num
  row_sum i := by rw [sum_add_distrib]; simp; norm_num
private def U5 : Distribution 4 := ⟨fun _ ↦ 1 / 5, by intros; norm_num, by norm_num⟩
private lemma refresh_stat : refresh.IsStationary U5 := by
  intro j; fin_cases j <;> norm_num [U5, refresh, permStep, Fin.sum_univ_succ]
example : (∀ t ≤ 1, ∀ x y, mass refresh U5 t x = mass refresh U5 t y) ∧
    ¬ (∀ x y, mass refresh U5 2 x = mass refresh U5 2 y) := by
  have r : ∀ i, refresh.prob i i = 1 / 10 := by
    intro i; fin_cases i <;> norm_num [refresh, permStep]
  have oneStep : ∀ t ≤ 1, ∀ x y, mass refresh U5 t x = mass refresh U5 t y := by
    apply (prefix_iff ..).mpr; refine ⟨by intro; norm_num [U5], ?_⟩
    intro t ht x y; interval_cases t
    · simp [matPow]
    · simpa [matPow] using (r x).trans (r y).symm
  refine ⟨oneStep, ?_⟩; intro e
  have h : ∀ t ≤ 2, ∀ x y, mass refresh U5 t x = mass refresh U5 t y := by
    intro t ht; by_cases eq : t = 2; exact eq ▸ e; exact oneStep t (by omega)
  have bad := ((prefix_iff ..).mp h).2 2 le_rfl 0 2
  norm_num [matPow, refresh, permStep, Fin.sum_univ_succ] at bad

end MathlibExtTest.RandomTargetLaw
