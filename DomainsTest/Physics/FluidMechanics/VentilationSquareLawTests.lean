/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Physics.FluidMechanics.VentilationSquareLaw
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open scoped BigOperators
open FluidDynamics.Hydraulics.PipeNetwork

private abbrev Parallel {n : ℕ} (R q : Fin n → ℝ) (d Q : ℝ) : Prop :=
  IsPipeFlowEquations (fun _ => false) (fun _ => true) R q
      (fun v => if v then Q else -Q) (fun v => if v then 0 else d) ∧
    ((∀ e, 0 ≤ q e) ∨ (∀ e, q e ≤ 0))

-- Branch values and series sum at flow -2: drops -8 and -12, powers 16 and 24.
example : (∑ e : Fin 2, (![2, 3] : Fin 2 → ℝ) e * (-2) * |(-2 : ℝ)|) = -20 ∧
    (-2 : ℝ) * (2 * (-2) * |(-2 : ℝ)|) = 16 ∧
    (-2 : ℝ) * (3 * (-2) * |(-2 : ℝ)|) = 24 ∧
    (2 + 3 : ℝ) * (-2) * |(-2 : ℝ)| = -20 := by
  norm_num [Fin.sum_univ_two, abs_of_nonpos]

-- No pipes in series means no drop, even at nonzero signed flow.
example (R : Fin 0 → ℝ) : (∑ e, R e * (-2) * |(-2 : ℝ)|) = 0 := by simp

-- With R = [4, 16], the drops at q = [2, 1] both equal 16.
-- The reciprocal square roots sum to 3/4, so the effective resistance is 16/9.
example : Parallel ![4, 16] ![2, 1] 16 3 ∧
    (1 / Real.sqrt 4 + 1 / Real.sqrt 16 : ℝ) = 3 / 4 ∧
    (1 / Real.sqrt (16 / 9) : ℝ) = 3 / 4 ∧
    (16 / 9 : ℝ) * 3 * |(3 : ℝ)| = 16 := by
  have hs₄ : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hs₁₆ : Real.sqrt 16 = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsₑ : Real.sqrt (16 / 9) = 4 / 3 := by
    rw [show (16 / 9 : ℝ) = (4 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨⟨(pipeFlowEquations_parallel_iff _ _ _ _).2 ⟨?_, ?_⟩, Or.inl ?_⟩, ?_⟩
  · intro e
    fin_cases e <;> norm_num [abs_of_nonneg]
  · norm_num [Fin.sum_univ_two]
  · intro e
    fin_cases e <;> norm_num
  · norm_num [hs₄, hs₁₆, hsₑ, abs_of_nonneg]

-- Reverse the total and branch directions, and the drop changes sign.
example : Parallel ![4, 16] ![-2, -1] (-16) (-3) ∧
    (16 / 9 : ℝ) * (-3) * |(-3 : ℝ)| = -16 := by
  refine ⟨⟨(pipeFlowEquations_parallel_iff _ _ _ _).2 ⟨?_, ?_⟩, Or.inr ?_⟩, ?_⟩
  · intro e
    fin_cases e <;> norm_num [abs_of_nonpos]
  · norm_num [Fin.sum_univ_two]
  · intro e
    fin_cases e <;> norm_num
  · norm_num [abs_of_nonpos]

-- At zero drop and positive resistance, both branch flows must vanish.
example (q : Fin 2 → ℝ) : Parallel ![4, 16] q 0 0 ↔ q = 0 := by
  constructor
  · intro h
    have hdrop := ((pipeFlowEquations_parallel_iff _ _ _ _).1 h.1).1
    funext e
    have he := (hdrop e).symm
    fin_cases e <;> simpa [mul_eq_zero] using he
  · rintro rfl
    exact ⟨(pipeFlowEquations_parallel_iff _ _ _ _).2 ⟨by simp, by simp⟩, Or.inl (by simp)⟩

-- A nonzero drop is impossible with an ideal branch, regardless of the other flow.
example (q : Fin 2 → ℝ) : ¬ Parallel ![0, 4] q 1 (-2) := by
  intro h
  have hdrop := ((pipeFlowEquations_parallel_iff _ _ _ _).1 h.1).1 0
  norm_num at hdrop

-- With just one ideal branch, the full reverse flow must go through it.
example : ∃! q : Fin 2 → ℝ, Parallel ![0, 4] q 0 (-2) := by
  refine ⟨![-2, 0], ⟨(pipeFlowEquations_parallel_iff _ _ _ _).2 ⟨?_, ?_⟩, Or.inr ?_⟩, ?_⟩
  · intro e
    fin_cases e <;> norm_num
  · norm_num [Fin.sum_univ_two]
  · intro e
    fin_cases e <;> norm_num
  · intro q hql
    obtain ⟨hdrop, hsum⟩ := (pipeFlowEquations_parallel_iff _ _ _ _).1 hql.1
    have hz : q 1 = 0 := by simpa [mul_eq_zero] using (hdrop 1).symm
    rw [Fin.sum_univ_two, hz, add_zero] at hsum
    funext e
    fin_cases e
    · simpa using hsum.symm
    · simpa using hz

-- Two ideal branches can each take the whole flow, leaving the nonideal one idle.
example : ∃ q q' : Fin 3 → ℝ,
    q ≠ q' ∧ Parallel ![0, 0, 4] q 0 3 ∧ Parallel ![0, 0, 4] q' 0 3 := by
  refine ⟨![3, 0, 0], ![0, 3, 0], ?_, ?_, ?_⟩
  · intro h
    have h₀ := congrFun h 0
    norm_num at h₀
  all_goals
    refine ⟨(pipeFlowEquations_parallel_iff _ _ _ _).2 ⟨?_, ?_⟩, Or.inl ?_⟩
    · intro e
      fin_cases e <;> norm_num
    · norm_num [Fin.sum_univ_succ]
    · intro e
      fin_cases e <;> norm_num

-- Zero drop and zero net flow alone do not admit opposing ideal-branch flows.
example : ¬ Parallel ![0, 0, 4] ![1, -1, 0] 0 0 := by
  intro h
  rcases h.2 with hp | hn
  · have h₁ := hp 1
    norm_num at h₁
  · have h₀ := hn 0
    norm_num at h₀

-- Public client: the law gives the effective nonlinear drop relation for two equal branches.
example (d Q : ℝ) : (∃ q : Fin 2 → ℝ, Parallel (fun _ => 4) q d Q) ↔ d = Q * |Q| := by
  obtain ⟨r, _, hrecip, hsplit⟩ :=
    (ventilation_square_law (fun _ : Fin 2 => (4 : ℝ)) (fun _ => by norm_num)).2.2.1
      (by infer_instance) (fun _ => by norm_num)
  have hs₄ : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [Fin.sum_univ_two, hs₄] at hrecip
  norm_num at hrecip
  simpa only [hrecip, one_mul] using hsplit d Q
