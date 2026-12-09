/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.Graph.ArcNetworkLaplacian
import PhyslibExt.FluidDynamics.Hydraulics.PipeNetworkParallel
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open Matrix
open MathlibExt.Combinatorics.Graph.ArcNetwork
open MathlibExt.Combinatorics.Graph.ArcNetworkLaplacian
open FluidDynamics.Hydraulics.PipeNetwork

private abbrev twoPipeIncidence : Matrix Bool (Fin 2) ℝ :=
  incidenceMatrix (fun _ => false) (fun _ => true)

private abbrev twoPipeResistance : Fin 2 → ℝ := ![4, 16]

-- Independent forward split: the terminal inflows are -3 and 3,
-- and the two signed branch drops are 4·2² = 16 and 16·1² = 16.
example : twoPipeIncidence.mulVec ![2, 1] = (fun v => if v then 3 else -3) ∧
    -(twoPipeIncidenceᵀ.mulVec (fun v => if v then 0 else 16)) =
      (fun e => twoPipeResistance e * (![2, 1] : Fin 2 → ℝ) e * |(![2, 1] : Fin 2 → ℝ) e|) := by
  constructor
  · funext v
    cases v <;> rw [twoPipeIncidence, incidence_mulVec] <;> norm_num [Fin.sum_univ_two]
  · funext e
    simp only [Pi.neg_apply, twoPipeIncidence, incidenceMatrix_transpose_mulVec_apply]
    fin_cases e <;> norm_num [twoPipeResistance, abs_of_nonneg]

-- Independent reverse split: the terminal inflows and both branch drops reverse sign.
example : twoPipeIncidence.mulVec ![-2, -1] = (fun v => if v then -3 else 3) ∧
    -(twoPipeIncidenceᵀ.mulVec (fun v => if v then 0 else -16)) =
      (fun e => twoPipeResistance e * (![-2, -1] : Fin 2 → ℝ) e * |(![-2, -1] : Fin 2 → ℝ) e|) := by
  constructor
  · funext v
    cases v <;> rw [twoPipeIncidence, incidence_mulVec] <;> norm_num [Fin.sum_univ_two]
  · funext e
    simp only [Pi.neg_apply, twoPipeIncidence, incidenceMatrix_transpose_mulVec_apply]
    fin_cases e <;> norm_num [twoPipeResistance, abs_of_nonpos]

-- A positive drop is incompatible with the reverse split, even at the correct total flow.
example : ¬ IsPipeFlowEquations (fun _ => false) (fun _ => true)
    twoPipeResistance ![-2, -1] (fun v => if v then -3 else 3) (fun v => if v then 0 else 16) := by
  intro h
  have hdrop := pipeFlowEquations_head_drop h 0
  norm_num [twoPipeResistance, abs_of_nonpos] at hdrop

-- Keeping the correct reverse drop, the wrong total flow gives terminal power 32
-- instead of the independently computed branch dissipation 32 + 16 = 48.
example : ¬ IsPipeFlowEquations (fun _ => false) (fun _ => true)
    twoPipeResistance ![-2, -1] (fun v => if v then -2 else 2) (fun v => if v then 0 else -16) := by
  intro h
  have hpower := pipeFlowEquations_dissipation h
  norm_num [dotProduct, Fintype.sum_bool, Fin.sum_univ_two, twoPipeResistance, abs_of_nonpos] at hpower

-- With no pipes the imposed terminal flow must be zero, but the drop is unrestricted.
example (d Q : ℝ) (R q : Fin 0 → ℝ) :
    IsPipeFlowEquations (fun _ => false) (fun _ => true) R q
        (fun v => if v then Q else -Q) (fun v => if v then 0 else d) ↔ Q = 0 := by
  rw [pipeFlowEquations_parallel_iff]
  simp

-- One pipe carrying -2 at resistance 3 gives a drop of -12, not +12.
example : IsPipeFlowEquations (fun _ => false) (fun _ => true)
    (fun _ : Unit => 3) (fun _ => -2)
    (fun v => if v then -2 else 2) (fun v => if v then 0 else -12) := by
  have h := (pipeFlowEquations_parallel_iff (fun _ : Unit => 3) (fun _ => -2) (-12) (-2)).2
    ⟨by norm_num [abs_of_nonpos], by simp⟩
  norm_num at h
  exact h

-- The same branch flow cannot satisfy continuity at a different terminal flow.
example : ¬ IsPipeFlowEquations (fun _ => false) (fun _ => true)
    (fun _ : Unit => 3) (fun _ => -2)
    (fun v => if v then -1 else 1) (fun v => if v then 0 else -12) := by
  intro h
  have hsum := ((pipeFlowEquations_parallel_iff _ _ (-12) (-1)).1 (by simpa using h)).2
  norm_num at hsum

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
