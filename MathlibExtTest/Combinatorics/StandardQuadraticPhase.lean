/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.StandardQuadraticPhase
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for the standard quadratic phase

The tests check odd and nonconstant even Gaussian moments and specialize
`MetaMathlibExt.standard_quadratic_phase_expansion` to a one-dimensional
asymmetric interval through degree two.
-/

namespace MathlibExtTest.Combinatorics.StandardQuadraticPhase

open MetaMathlibExt MeasureTheory
open scoped BigOperators

example : quadraticPhaseGaussianMoment 1 (fun _ => 1) = 0 := by
  simp [quadraticPhaseGaussianMoment]

example : quadraticPhaseGaussianMoment 1 (fun _ => 2) = Real.pi ^ ((1 : ℝ) / 2) / 2 := by
  have hodd : ¬ Odd (2 : ℕ) := by decide
  simp [quadraticPhaseGaussianMoment, hodd]
  ring

private theorem indices_degree_two :
    quadraticPhaseMultiIndices 1 2 =
      {fun _ => 0, fun _ => 1, fun _ => 2} := by
  classical
  ext α
  have hα : α = fun _ => α 0 := by
    funext j
    fin_cases j
    rfl
  rw [hα]
  simp only [quadraticPhaseMultiIndices, Finset.mem_filter, Fintype.mem_piFinset,
    Finset.mem_range, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨h, hsum⟩
    have hn : α 0 = 0 ∨ α 0 = 1 ∨ α 0 = 2 := by omega
    rcases hn with hn | hn | hn <;> simp [hn]
  · rintro (h | h | h) <;> simp_all

example (A : (Fin 1 → ℝ) → ℂ) (hA : AnalyticOnNhd ℝ A Set.univ)
    (a : (Fin 1 → ℕ) → ℂ)
    (p : FormalMultilinearSeries ℝ (Fin 1 → ℝ) ℂ)
    (hTaylor : HasFPowerSeriesAt A p 0)
    (hcoeff : ∀ (n : ℕ) (x : Fin 1 → ℝ),
      p n (fun _ => x) =
        ∑ α ∈ (quadraticPhaseMultiIndices 1 n).filter (fun α => ∑ j, α j = n),
          a α * ∏ j, (x j : ℂ) ^ (α j)) :
    Asymptotics.IsBigO Filter.atTop
      (fun t : ℝ =>
        (∫ x in Set.pi Set.univ (fun _ : Fin 1 => Set.Icc (-1 : ℝ) 2),
          A x * (Real.exp (-t * (x 0) ^ 2) : ℂ)) -
        (a (fun _ => 0) * ((Real.pi ^ ((1 : ℝ) / 2) : ℝ) : ℂ) *
            (Real.rpow t (-(1 : ℝ) / 2) : ℂ) +
          a (fun _ => 2) * ((Real.pi ^ ((1 : ℝ) / 2) / 2 : ℝ) : ℂ) *
            (Real.rpow t (-(3 : ℝ) / 2) : ℂ)))
      (fun t : ℝ => Real.rpow t (-2)) := by
  have hNcompact : IsCompact (Set.pi Set.univ (fun _ : Fin 1 => Set.Icc (-1 : ℝ) 2)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hNnhds : Set.pi Set.univ (fun _ : Fin 1 => Set.Icc (-1 : ℝ) 2) ∈
      nhds (0 : Fin 1 → ℝ) := by
    exact set_pi_mem_nhds Set.finite_univ fun _ _ =>
      Icc_mem_nhds (by norm_num) (by norm_num)
  have h := standard_quadratic_phase_expansion 1 (by norm_num)
    (Set.pi Set.univ (fun _ : Fin 1 => Set.Icc (-1 : ℝ) 2)) Set.univ
    hNcompact hNnhds isOpen_univ (Set.subset_univ _) A hA a p hTaylor hcoeff 2
  have hodd : ¬ Odd (2 : ℕ) := by decide
  have hzero : (fun _ : Fin 1 => (0 : ℕ)) ≠ (fun _ => 1) := by
    intro he
    have := congrFun he 0
    norm_num at this
  have hzero2 : (fun _ : Fin 1 => (0 : ℕ)) ≠ (fun _ => 2) := by
    intro he
    have := congrFun he 0
    norm_num at this
  have hone2 : (fun _ : Fin 1 => (1 : ℕ)) ≠ (fun _ => 2) := by
    intro he
    have := congrFun he 0
    norm_num at this
  convert h using 1
  · funext t
    simp only [indices_degree_two, Finset.sum_insert, Finset.sum_singleton,
      Finset.mem_insert, Finset.mem_singleton, hzero, hzero2, hone2, or_self, not_false_eq_true]
    norm_num [quadraticPhaseGaussianMoment, hodd]
    simp
    ring_nf
    simp
  · funext t
    congr 1
    norm_num

end MathlibExtTest.Combinatorics.StandardQuadraticPhase
