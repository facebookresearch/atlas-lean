/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.ResourceConsumerGlobalAttraction
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Tests for the logistic resource–consumer system with two consumers: the weighted competition
matrix of a concrete parameter set, its positive equilibrium, and the convergence of every
positive solution to it through the two-consumer criterion. -/

namespace DomainsTest.Biology.Dynamics.ResourceConsumerGlobalAttraction

open Filter Topology
open WantedExt.Biology.ResourceConsumerGlobalAttractionWanted
open MathlibExt.Biology.Dynamics.ReplicatorLotkaVolterra

/-- The competition matrix of the example: `1/2` on the diagonal, `0` off it. -/
noncomputable abbrev competition : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal fun _ => 1 / 2

/-- With unit efficiencies, the weighted competition matrix has entries `1/2` on the diagonal and
`0` off it. -/
example : weightedCompetition (fun _ => 1) competition 0 0 = 1 / 2 ∧
    weightedCompetition (fun _ => 1) competition 0 1 = 0 := by
  norm_num [weightedCompetition, competition]

/-- For `r = K = 3`, unit capture rates and efficiencies and death rates `1/2`, the state with all
coordinates `1` is an equilibrium. -/
theorem isEquilibrium :
    lvField (growth 3 fun _ : Fin 2 => 1 / 2)
      (interaction 3 3 (fun _ => 1) (fun _ => 1) competition) (fun _ => 1) = 0 := by
  funext k
  rcases k with _ | k
  · norm_num [lvField, growth, interaction, Fintype.sum_option]
  · fin_cases k <;>
      norm_num [lvField, growth, interaction, competition, Fintype.sum_option, Fin.sum_univ_two]

/-- There every solution from a state with positive coordinates converges to that equilibrium,
by the two-consumer criterion `0 < sqrt (1/4)`. -/
example (z₀ : Option (Fin 2) → ℝ) (hz₀ : ∀ k, 0 < z₀ k) (z : ℝ → Option (Fin 2) → ℝ)
    (hz0 : z 0 = z₀)
    (hz : IsIntegralCurveOn z (fun _ => lvField (growth 3 fun _ : Fin 2 => 1 / 2)
      (interaction 3 3 (fun _ => 1) (fun _ => 1) competition)) (Set.Ici 0)) :
    Tendsto z atTop (𝓝 fun _ => 1) :=
  (coexistence_attracts_positiveOrthant 2 3 3 (fun _ => 1) (fun _ => 1) (fun _ => 1 / 2)
    competition (fun _ => 1) (by norm_num) (by norm_num) (fun _ => by norm_num)
    (fun _ => by norm_num) (fun _ => by norm_num)
    (fun i j => by
      by_cases h : i = j
      · simp [competition, h]
      · simp [competition, h])
    (fun i => by simp [competition]) (fun _ => by norm_num) isEquilibrium
    (Or.inr ⟨0, 1, by decide, fun k => by fin_cases k <;> simp,
      by norm_num [competition]⟩) z₀ hz₀).2 z hz0 hz

end DomainsTest.Biology.Dynamics.ResourceConsumerGlobalAttraction
