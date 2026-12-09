/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.SnowdriftGame
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for the snowdrift game

With benefit `b = 2` and cost `c = 1`, check the payoff matrices and fitnesses, that the
interior rest point is `x* = 2 / 3`, that a solution from `(1 / 2, 1 / 2)` exists and converges
to `(2 / 3, 1 / 3)`, and that both pure states are unstable. Two boundary probes show that the
hypotheses of the convergence clauses cannot be dropped: the pure states are rest points of the
snowdrift game, so solutions starting there stay there, and in the Prisoner's Dilemma the
all-cooperator state is a rest point, so cooperation survives when no defector is present.
-/

namespace DomainsTest.Biology.Ecology.SnowdriftGame

open Filter Matrix Topology
open Domains.Biology.Ecology.SnowdriftGame
open MathlibExt.Biology.Dynamics.Replicator (IsSolution IsRestPoint meanFitness isSolution_const)
open WantedExt.Biology.Ecology.BoundaryESSStabilityWanted (simplex)
open WantedExt.Biology.Ecology.EvolutionaryFolkTheoremWanted (IsLyapunovStable)

example : payoffMatrix 2 1 = !![3 / 2, 1; 2, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [payoffMatrix]

example : prisonersDilemmaMatrix 2 1 = !![1, -1; 2, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [prisonersDilemmaMatrix]

-- Half cooperators: `f_C = 5 / 4` and `f_D = 1`, so the mean fitness is `9 / 8`.
example : (payoffMatrix 2 1 *ᵥ ![1 / 2, 1 / 2]) 0 = 5 / 4 ∧
    (payoffMatrix 2 1 *ᵥ ![1 / 2, 1 / 2]) 1 = 1 ∧
    meanFitness (fun z => payoffMatrix 2 1 *ᵥ z) ![1 / 2, 1 / 2] = 9 / 8 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  norm_num [meanFitness, Fin.sum_univ_two]

-- In the Prisoner's Dilemma, half cooperators give `f_C = 0` and `f_D = 1`.
example : (prisonersDilemmaMatrix 2 1 *ᵥ ![1 / 2, 1 / 2]) 0 = 0 ∧
    (prisonersDilemmaMatrix 2 1 *ᵥ ![1 / 2, 1 / 2]) 1 = 1 := by
  norm_num

private theorem snowdrift_two_one_xs : (2 : ℝ) * (2 - 1) / (2 * 2 - 1) = 2 / 3 := by
  norm_num

private theorem snowdrift_two_one_state : (![2 / 3, 1 / 3] : Fin 2 → ℝ) =
    ![2 * (2 - 1) / (2 * 2 - 1), 1 - 2 * (2 - 1) / (2 * 2 - 1)] := by
  ext i
  fin_cases i <;> norm_num

private theorem snowdrift_two_one_half_mem : (![1 / 2, 1 / 2] : Fin 2 → ℝ) ∈ simplex (Fin 2) :=
  ⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_two]⟩

-- The interior rest point is `(2 / 3, 1 / 3)`, by the theorem and by direct computation.
example : IsRestPoint (fun z => payoffMatrix 2 1 *ᵥ z) ![2 / 3, 1 / 3] := by
  obtain ⟨-, -, -, -, -, -, hrest, -⟩ := stable_coexistence (b := 2) (c := 1) one_pos one_lt_two
  refine (hrest _ ⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_two]⟩).2 ?_
  norm_num

example : IsRestPoint (fun z => payoffMatrix 2 1 *ᵥ z) ![2 / 3, 1 / 3] := fun i => by
  fin_cases i <;> norm_num [meanFitness, Fin.sum_univ_two]

-- The state with half cooperators is no rest point.
example : ¬ IsRestPoint (fun z => payoffMatrix 2 1 *ᵥ z) ![1 / 2, 1 / 2] := fun h => by
  have := h 0
  norm_num [meanFitness, Fin.sum_univ_two] at this

-- The convergence clause is not vacuous: a solution from `(1 / 2, 1 / 2)` exists, increases its
-- cooperator frequency and converges to `(2 / 3, 1 / 3)`.
example : ∃ y : ℝ → Fin 2 → ℝ, y 0 = ![1 / 2, 1 / 2] ∧
    IsSolution (fun z => payoffMatrix 2 1 *ᵥ z) y ∧ MonotoneOn (fun t => y t 0) (Set.Ici 0) ∧
    Tendsto y atTop (𝓝 ![2 / 3, 1 / 3]) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hex, hdyn, -⟩ :=
    stable_coexistence (b := 2) (c := 1) one_pos one_lt_two
  obtain ⟨y, hy0, hy⟩ := hex _ snowdrift_two_one_half_mem
  have h := hdyn y hy (hy0 ▸ snowdrift_two_one_half_mem) (by rw [hy0]; norm_num)
    (by rw [hy0]; norm_num)
  refine ⟨y, hy0, hy, (h.2.1 (by rw [hy0, snowdrift_two_one_xs]; norm_num)).1, ?_⟩
  rw [snowdrift_two_one_state]
  exact h.2.2.2.1

-- Both pure states are unstable, and the interior rest point is stable.
example : IsLyapunovStable (payoffMatrix 2 1) ![2 / 3, 1 / 3] ∧
    ¬ IsLyapunovStable (payoffMatrix 2 1) ![0, 1] ∧
    ¬ IsLyapunovStable (payoffMatrix 2 1) ![1, 0] := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hstab, -, h01, -, h10, -⟩ :=
    stable_coexistence (b := 2) (c := 1) one_pos one_lt_two
  rw [snowdrift_two_one_state]
  exact ⟨hstab, h01, h10⟩

-- Boundary probe: the pure states are rest points, so the constant solutions there never
-- approach `(2 / 3, 1 / 3)`. Convergence needs both strategies present at time `0`.
example : IsSolution (fun z => payoffMatrix 2 1 *ᵥ z) (fun _ => ![0, 1]) ∧
    ¬ Tendsto (fun _ : ℝ => (![0, 1] : Fin 2 → ℝ)) atTop (𝓝 ![2 / 3, 1 / 3]) := by
  refine ⟨isSolution_const fun i => ?_, fun h => ?_⟩
  · fin_cases i <;> norm_num [meanFitness, Fin.sum_univ_two]
  · have := tendsto_nhds_unique tendsto_const_nhds h
    have := congrFun this 0
    norm_num at this

-- Boundary probe: in the Prisoner's Dilemma the all-cooperator state is a rest point, so
-- cooperation survives when no defector is present; extinction needs `y₁(0) > 0`.
example : IsSolution (fun z => prisonersDilemmaMatrix 2 1 *ᵥ z) (fun _ => ![1, 0]) ∧
    ¬ Tendsto (fun _ : ℝ => (![1, 0] : Fin 2 → ℝ) 0) atTop (𝓝 0) := by
  refine ⟨isSolution_const fun i => ?_, fun h => ?_⟩
  · fin_cases i <;> norm_num [meanFitness, Fin.sum_univ_two]
  · have := tendsto_nhds_unique tendsto_const_nhds h
    norm_num at this

-- In the Prisoner's Dilemma every solution with defectors present loses its cooperators.
example (y : ℝ → Fin 2 → ℝ) (hy : IsSolution (fun z => prisonersDilemmaMatrix 2 1 *ᵥ z) y)
    (hy0 : y 0 = ![1 / 2, 1 / 2]) : Tendsto (fun t => y t 0) atTop (𝓝 0) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hext⟩ :=
    stable_coexistence (b := 2) (c := 1) one_pos one_lt_two
  exact hext y hy (hy0 ▸ snowdrift_two_one_half_mem) (by rw [hy0]; norm_num)

end DomainsTest.Biology.Ecology.SnowdriftGame
