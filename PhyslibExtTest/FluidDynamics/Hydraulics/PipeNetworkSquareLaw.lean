/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.FluidDynamics.Hydraulics.PipeNetworkSquareLaw
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open FluidDynamics.Hydraulics.PipeNetwork

-- At resistances 4 and 16, flows 2 and 1 give a common drop of 16.
-- Their reciprocal square roots sum to 3/4, giving equivalent resistance 16/9.
example : IsSameDirectionParallelFlow ![4, 16] 16 3 ![2, 1] ∧
    (1 / Real.sqrt 4 + 1 / Real.sqrt 16 : ℝ) = 3 / 4 ∧
    (1 / Real.sqrt (16 / 9) : ℝ) = 3 / 4 ∧
    (16 / 9 : ℝ) * 3 * |(3 : ℝ)| = 16 := by
  have hs₄ : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hs₁₆ : Real.sqrt 16 = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsₑ : Real.sqrt (16 / 9) = 4 / 3 := by
    rw [show (16 / 9 : ℝ) = (4 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨(sameDirectionParallelFlow_iff _ _ _ _).2 ⟨?_, ?_, Or.inl ?_⟩, ?_⟩
  · intro e
    fin_cases e <;> norm_num [abs_of_nonneg]
  · norm_num [Fin.sum_univ_two]
  · intro e
    fin_cases e <;> norm_num
  · norm_num [hs₄, hs₁₆, hsₑ, abs_of_nonneg]

-- Reverse the total and branch directions, and the drop changes sign.
example : IsSameDirectionParallelFlow ![4, 16] (-16) (-3) ![-2, -1] ∧
    (16 / 9 : ℝ) * (-3) * |(-3 : ℝ)| = -16 := by
  refine ⟨(sameDirectionParallelFlow_iff _ _ _ _).2 ⟨?_, ?_, Or.inr ?_⟩, ?_⟩
  · intro e
    fin_cases e <;> norm_num [abs_of_nonpos]
  · norm_num [Fin.sum_univ_two]
  · intro e
    fin_cases e <;> norm_num
  · norm_num [abs_of_nonpos]

-- At zero drop and positive resistance, both branch flows must vanish.
example (q : Fin 2 → ℝ) : IsSameDirectionParallelFlow ![4, 16] 0 0 q ↔ q = 0 := by
  constructor
  · intro h
    have hdrop := ((sameDirectionParallelFlow_iff _ _ _ _).1 h).1
    funext e
    have he := (hdrop e).symm
    fin_cases e <;> simpa [mul_eq_zero] using he
  · rintro rfl
    exact (sameDirectionParallelFlow_iff _ _ _ _).2 ⟨by simp, by simp, Or.inl (by simp)⟩

-- A nonzero drop is impossible with an ideal branch.
example (q : Fin 2 → ℝ) : ¬ IsSameDirectionParallelFlow ![0, 4] 1 (-2) q := by
  intro h
  have hdrop := ((sameDirectionParallelFlow_iff _ _ _ _).1 h).1 0
  norm_num at hdrop

-- With just one ideal branch, the full reverse flow must go through it.
example : ∃! q : Fin 2 → ℝ, IsSameDirectionParallelFlow ![0, 4] 0 (-2) q := by
  refine ⟨![-2, 0], (sameDirectionParallelFlow_iff _ _ _ _).2 ⟨?_, ?_, Or.inr ?_⟩, ?_⟩
  · intro e
    fin_cases e <;> norm_num
  · norm_num [Fin.sum_univ_two]
  · intro e
    fin_cases e <;> norm_num
  · intro q hq
    obtain ⟨hdrop, hsum, _⟩ := (sameDirectionParallelFlow_iff _ _ _ _).1 hq
    have hz : q 1 = 0 := by simpa [mul_eq_zero] using (hdrop 1).symm
    rw [Fin.sum_univ_two, hz, add_zero] at hsum
    funext e
    fin_cases e
    · simpa using hsum.symm
    · simpa using hz

-- Two ideal branches can each take the whole flow, leaving the nonideal one idle.
example : ∃ q q' : Fin 3 → ℝ,
    q ≠ q' ∧ IsSameDirectionParallelFlow ![0, 0, 4] 0 3 q ∧
      IsSameDirectionParallelFlow ![0, 0, 4] 0 3 q' := by
  refine ⟨![3, 0, 0], ![0, 3, 0], ?_, ?_, ?_⟩
  · intro h
    have h₀ := congrFun h 0
    norm_num at h₀
  all_goals
    refine (sameDirectionParallelFlow_iff _ _ _ _).2 ⟨?_, ?_, Or.inl ?_⟩
    · intro e
      fin_cases e <;> norm_num
    · norm_num [Fin.sum_univ_succ]
    · intro e
      fin_cases e <;> norm_num

-- Zero drop and zero net flow alone do not admit opposing ideal-branch flows.
example : ¬ IsSameDirectionParallelFlow ![0, 0, 4] 0 0 ![1, -1, 0] := by
  intro h
  rcases ((sameDirectionParallelFlow_iff _ _ _ _).1 h).2.2 with hp | hn
  · have h₁ := hp 1
    norm_num at h₁
  · have h₀ := hn 0
    norm_num at h₀

-- Client of the named parallel theorem: two branches of resistance 4 combine to 1.
example (d Q : ℝ) : (∃ q : Fin 2 → ℝ, IsSameDirectionParallelFlow (fun _ => 4) d Q q) ↔
    d = Q * |Q| := by
  obtain ⟨r, _, hrecip, hsplit⟩ :=
    parallel_equivalent_resistance (R := fun _ : Fin 2 => 4) (fun _ => by norm_num)
  have hs₄ : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [Fin.sum_univ_two, hs₄] at hrecip
  norm_num at hrecip
  simpa only [hrecip, one_mul] using hsplit d Q

-- The headline theorem also gives the same series law for a one-pipe path.
example (q : Fin 1 → ℝ) (h : Fin 2 → ℝ)
    (hp : IsPipeFlowEquations Fin.castSucc Fin.succ (fun _ => 2) q
      (fun v => (if v = Fin.last 1 then (3 : ℝ) else 0) - (if v = 0 then 3 else 0)) h) :
    q 0 = 3 ∧ h 0 - h (Fin.last 1) = 18 := by
  obtain ⟨hq, hdrop⟩ := (pipe_network_square_law.{0, 0} (fun _ : Fin 1 => 2)).2.1 hp
  exact ⟨hq 0, by norm_num [Fin.sum_univ_one, abs_of_nonneg] at hdrop ⊢; exact hdrop⟩
