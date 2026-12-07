/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Transcriptomics.FragmentReassignment
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

/-!
# Tests for the reassignment mixture model for multi-mapped fragments

Three fragments and three transcripts. Fragment `0` aligns only to `t_1`; fragment `1` aligns to
`t_1` and `t_2` with equal quality `1/2`; fragment `2` aligns to `t_0` and `t_2` with unequal
qualities `1/2` and `1/4`. The pseudo-counts `a = (1, 0, 2)` and `b = (0, 1, 1)` differ, and the
starting point `π = (1/4, 1/2, 1/4)`, `θ = (1/2, 1/4, 1/4)` is not symmetric. Each definition is
evaluated directly by unfolding it, with values that change under a wrong index, a dropped `θ`
power, swapped pseudo-counts or a wrong normalization; the main theorems are then instantiated
at this model.
-/

@[expose] public section

open Finset MathlibExt.Probability.FiniteDist ProbabilityTheory.FiniteMixtureEM
open Domains.Biology.Transcriptomics.FragmentReassignment

namespace DomainsTest.Biology.Transcriptomics.FragmentReassignment

/-- The test model. -/
noncomputable def D3 : ReassignmentData (Fin 3) (Fin 3) where
  q := ![![0, 1, 0], ![0, 1 / 2, 1 / 2], ![1 / 2, 0, 1 / 4]]
  aligned := ![{1}, {1, 2}, {0, 2}]
  a := ![1, 0, 2]
  b := ![0, 1, 1]
  q_nonneg i j := by fin_cases i <;> fin_cases j <;> norm_num
  q_eq_zero_of_notMem i j h := by fin_cases i <;> fin_cases j <;> simp_all
  a_nonneg j := by fin_cases j <;> norm_num
  b_nonneg j := by fin_cases j <;> norm_num

/-- The starting fragment proportions. -/
noncomputable def π0 : Fin 3 → ℝ := ![1 / 4, 1 / 2, 1 / 4]

/-- The starting reassignment weights. -/
noncomputable def θ0 : Fin 3 → ℝ := ![1 / 2, 1 / 4, 1 / 4]

/-- The E-step weights at `(π0, θ0)`, computed by hand. -/
noncomputable def x1 : Fin 3 → Fin 3 → ℝ := ![![0, 1, 0], ![0, 2 / 3, 1 / 3], ![4 / 5, 0, 1 / 5]]

/-! ### The data -/

/-- Mapping qualities must vanish off the alignment set: data with `q 0 1 = 1` and
`aligned 0 = {0}` is not reassignment data. -/
example : ¬ ∃ D : ReassignmentData (Fin 1) (Fin 2), D.q = ![![1, 1]] ∧ D.aligned = ![{0}] := by
  rintro ⟨D, hq, ha⟩
  have h := D.q_eq_zero_of_notMem 0 1 (by simp [ha])
  simp [hq] at h

example : D3.y 0 = 0 ∧ D3.y 1 = 1 ∧ D3.y 2 = 1 := by
  simp [ReassignmentData.y, D3]

example : D3.y 0 ≠ 1 := by
  simp [ReassignmentData.y, D3]

example : D3.uniqueCount 1 = 1 ∧ D3.uniqueCount 0 = 0 ∧ D3.uniqueCount 2 = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- A fragment with no alignment is not ambiguous and is unique for no transcript: fragment `0`
aligns nowhere and fragment `1` only to `t_0`. -/
noncomputable def D0 : ReassignmentData (Fin 2) (Fin 2) where
  q := ![![0, 0], ![1, 0]]
  aligned := ![∅, {0}]
  a := 0
  b := 0
  q_nonneg i j := by fin_cases i <;> fin_cases j <;> norm_num
  q_eq_zero_of_notMem i j h := by fin_cases i <;> fin_cases j <;> simp_all
  a_nonneg _ := le_rfl
  b_nonneg _ := le_rfl

example : D0.y 0 = 0 := by
  simp [ReassignmentData.y, D0]

example : D0.uniqueCount 0 = 1 ∧ D0.uniqueCount 1 = 0 := by
  refine ⟨?_, ?_⟩ <;> decide

/-! ### Weights, likelihood factors and the complete-data likelihood -/

/-- `π_0 θ_0 q_20 = (1/4)(1/2)(1/2)`: the ambiguous fragment carries the `θ` factor. -/
example : D3.weight π0 θ0 2 0 = 1 / 16 := by
  simp [ReassignmentData.weight, ReassignmentData.y, D3, π0, θ0]
  norm_num

/-- The unique fragment carries no `θ` factor: `π_1 q_01 = 1/2`, not `π_1 θ_1 q_01 = 1/8`. -/
example : D3.weight π0 θ0 0 1 = 1 / 2 := by
  simp [ReassignmentData.weight, ReassignmentData.y, D3, π0, θ0]

theorem fragmentLik_zero : D3.fragmentLik π0 θ0 0 = 1 / 2 := by
  simp [ReassignmentData.fragmentLik, ReassignmentData.weight, ReassignmentData.y, D3, π0, θ0,
    Fin.sum_univ_three]

theorem fragmentLik_one : D3.fragmentLik π0 θ0 1 = 3 / 32 := by
  simp [ReassignmentData.fragmentLik, ReassignmentData.weight, ReassignmentData.y, D3, π0, θ0,
    Fin.sum_univ_three]
  norm_num

theorem fragmentLik_two : D3.fragmentLik π0 θ0 2 = 5 / 64 := by
  simp [ReassignmentData.fragmentLik, ReassignmentData.weight, ReassignmentData.y, D3, π0, θ0,
    Fin.sum_univ_three]
  norm_num

/-- The complete-data likelihood of the hard assignment `0 ↦ t_1`, `1 ↦ t_2`, `2 ↦ t_0` is
`(1/2) (1/32) (1/16)`. -/
example : D3.completeLik π0 θ0 ![![0, 1, 0], ![0, 0, 1], ![1, 0, 0]] = 1 / 1024 := by
  simp [ReassignmentData.completeLik, ReassignmentData.weight, ReassignmentData.y, D3, π0, θ0,
    Fin.prod_univ_three]
  norm_num

/-- A membership weight `2` squares its factor: `(1/16) ^ 2`. -/
example : D3.completeLik π0 θ0 ![![0, 0, 0], ![0, 0, 0], ![2, 0, 0]] = 1 / 256 := by
  simp [ReassignmentData.completeLik, ReassignmentData.weight, ReassignmentData.y, D3, π0, θ0,
    Fin.prod_univ_three]
  norm_num

/-! ### The E-step and the M-step -/

theorem eStep_eq : D3.eStep π0 θ0 = x1 := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [ReassignmentData.eStep, responsibility_apply, ReassignmentData.weight, ReassignmentData.y,
      D3, π0, θ0, x1, Fin.sum_univ_three] <;> norm_num

/-- The responsibility uses the fragment's own row: `4/5`, not `1/2` (equal split) or `1/16`. -/
example : D3.eStep π0 θ0 2 0 ≠ 1 / 2 ∧ D3.eStep π0 θ0 2 0 ≠ 1 / 16 := by
  rw [eStep_eq]
  simp only [x1]
  norm_num

/-- `π̂ = ((4/5 + 1)/6, (1 + 2/3)/6, (1/3 + 1/5 + 2)/6)`. -/
theorem piStep_x1 : D3.piStep x1 = ![3 / 10, 5 / 18, 19 / 45] := by
  funext j
  fin_cases j <;> simp [ReassignmentData.piStep, D3, x1, Fin.sum_univ_three] <;> norm_num

/-- Fragments `1` and `2` are ambiguous and fragment `0` is not: `∑ i, y i = 2`. -/
theorem sum_y : ∑ i, (D3.y i : ℝ) = 2 := by
  rw [Fin.sum_univ_three]
  simp [ReassignmentData.y, D3]
  norm_num

/-- `θ̂ = (4/5, 2/3 + 1, 1/3 + 1/5 + 1) / 4`: only the ambiguous fragments `1` and `2` count. -/
theorem thetaStep_x1 : D3.thetaStep x1 = ![1 / 5, 5 / 12, 23 / 60] := by
  funext j
  rw [ReassignmentData.thetaStep, sum_y]
  fin_cases j <;> simp [ReassignmentData.y, D3, x1, Fin.sum_univ_three] <;> norm_num

/-- Using the reassignment-weight update in place of the proportion update would give
`(4/5 + 0)/4 = 1/5`; it is not. -/
example : D3.piStep x1 0 ≠ 1 / 5 := by
  rw [piStep_x1]
  norm_num

/-- Off row-stochastic weights the denominator is `∑ i, ∑ k, x i k + ∑ k, a k = 9 + 3`, not
`card ι + ∑ k, a k = 6`: the update is `(4, 3, 5) / 12`. -/
example : D3.piStep (fun _ _ => 1) = ![1 / 3, 1 / 4, 5 / 12] := by
  funext j
  fin_cases j <;> simp [ReassignmentData.piStep, D3, Fin.sum_univ_three] <;> norm_num

/-- Off row-stochastic weights the denominator is `∑ i, y i + ∑ k, b k = 2 + 2`, not
`∑ i, ∑ k, x i k * y i + ∑ k, b k = 8`: the update is `(2, 3, 3) / 4`. -/
example : D3.thetaStep (fun _ _ => 1) = ![1 / 2, 3 / 4, 3 / 4] := by
  funext j
  simp only [ReassignmentData.thetaStep, one_mul, sum_y]
  fin_cases j <;> simp [D3, Fin.sum_univ_three] <;> norm_num

example : D3.emStep (π0, θ0) = (![3 / 10, 5 / 18, 19 / 45], ![1 / 5, 5 / 12, 23 / 60]) := by
  simp only [ReassignmentData.emStep, eStep_eq, piStep_x1, thetaStep_x1]

/-! ### Objectives -/

/-- With `log π = (1, 2, 3)` and `log θ = (5, 7, 11)` the M-step objective is
`∑ A_j log π_j + ∑ B_j log θ_j` for `A = (9/5, 5/3, 38/15)` and `B = (4/5, 5/3, 23/15)`. -/
example : D3.mObjective x1 ![Real.exp 1, Real.exp 2, Real.exp 3]
    ![Real.exp 5, Real.exp 7, Real.exp 11] = 679 / 15 := by
  simp [ReassignmentData.mObjective, ReassignmentData.y, Real.log_exp, D3, x1, Fin.sum_univ_three]
  norm_num

/-- `(1/2) (3/32) (5/64) · (1/4) · (1/4) · (1/4)^2 (1/4)`. -/
example : D3.penalizedLik π0 θ0 = 15 / 4194304 := by
  rw [ReassignmentData.penalizedLik, Fin.prod_univ_three, fragmentLik_zero, fragmentLik_one,
    fragmentLik_two]
  simp [D3, π0, θ0, Fin.prod_univ_three]
  norm_num

example : D3.penalizedLogLik π0 θ0
    = Real.log (1 / 2) + Real.log (3 / 32) + Real.log (5 / 64) + 5 * Real.log (1 / 4) := by
  rw [ReassignmentData.penalizedLogLik, Fin.sum_univ_three, fragmentLik_zero, fragmentLik_one,
    fragmentLik_two]
  simp [D3, π0, θ0, Fin.sum_univ_three]
  ring

/-! ### The theorems at the test model -/

theorem isDist_π0 : IsDist π0 :=
  ⟨fun j => by fin_cases j <;> norm_num [π0], by simp [π0, Fin.sum_univ_three]; norm_num⟩

theorem isDist_θ0 : IsDist θ0 :=
  ⟨fun j => by fin_cases j <;> norm_num [θ0], by simp [θ0, Fin.sum_univ_three]; norm_num⟩

theorem q_pos : ∀ i, ∃ j, 0 < D3.q i j := fun i => by
  fin_cases i
  · exact ⟨1, by norm_num [D3]⟩
  · exact ⟨1, by norm_num [D3]⟩
  · exact ⟨0, by norm_num [D3]⟩

theorem hN : 0 < (Fintype.card (Fin 3) : ℝ) + ∑ k, D3.a k := by
  simp [D3, Fin.sum_univ_three]
  norm_num

theorem hY : 0 < ∑ i, (D3.y i : ℝ) + ∑ k, D3.b k := by
  rw [sum_y]
  simp [D3, Fin.sum_univ_three]
  norm_num

/-- Clause 3 at fragment `1`: the weights are `π_j θ_j / (π_1 θ_1 + π_2 θ_2)` on `{1, 2}`. -/
example : D3.eStep π0 θ0 1 2
    = π0 2 * θ0 2 / (π0 1 * θ0 1 + π0 2 * θ0 2) := by
  rw [D3.eStep_eq_of_q_eq (c := 1 / 2) (by decide) (by norm_num)
    (fun j hj => by fin_cases j <;> simp_all [D3])]
  simp [D3]

example : D3.penalizedLik π0 θ0 ≤ D3.penalizedLik (D3.emStep (π0, θ0)).1 (D3.emStep (π0, θ0)).2 :=
  D3.penalizedLik_le_penalizedLik_emStep isDist_π0 isDist_θ0

example : Monotone fun n => D3.penalizedLogLik (D3.emStep^[n] (π0, θ0)).1
    (D3.emStep^[n] (π0, θ0)).2 :=
  D3.monotone_penalizedLogLik_iterate isDist_π0 isDist_θ0
    (fun j => by fin_cases j <;> norm_num [π0]) (fun j => by fin_cases j <;> norm_num [θ0]) q_pos
    hN hY

example (n : ℕ) : D3.eStep (D3.emStep^[n] (π0, θ0)).1 (D3.emStep^[n] (π0, θ0)).2 0 1 = 1 :=
  D3.eStep_iterate_eq_one isDist_π0 isDist_θ0 (fun j => by fin_cases j <;> norm_num [π0])
    (fun j => by fin_cases j <;> norm_num [θ0]) q_pos hN hY rfl n

end DomainsTest.Biology.Transcriptomics.FragmentReassignment
