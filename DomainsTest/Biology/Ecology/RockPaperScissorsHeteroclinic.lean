/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.RockPaperScissorsHeteroclinic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Checks for the heteroclinic cycle of rock–paper–scissors when `det A < 0`

* Losses `a = (1, 1, 1)` and wins `b = (1/2, 1/2, 1/2)`: `det A = -7/8` and the interior rest point
  is the barycenter. The reweighted relative entropy `V` increases at `x = (1/2, 1/4, 1/4)`: its
  rate of decrease `lyapunovRate` is `-1/96` there. On the edge `x₃ = 0` the flow runs from `e₁` to
  `e₂`: at `(1/2, 1/2, 0)` the velocity is `(-3/16, 3/16, 0)`. At `e₁` strategy 2 invades, with
  payoff advantage `1/2`, and strategy 3 does not, with payoff advantage `-1`. A solution starting
  at `(1/2, 1/4, 1/4)` exists; by `omegaLimit_heteroclinic_of_det_neg` the product of its
  frequencies tends to `0`, and `e₁`, `(1/2, 1/2, 0)` and `(0, 1/4, 3/4)` are cluster points.
* `a = (1, 2, 3)` and `b = (1, 1, 1)`: `det A = -5` and the interior rest point is
  `z = (1/2, 1/4, 1/4)`, where every payoff is `-1/4`. A solution starting at the barycenter exists,
  and every point of the boundary of `S₃` is a cluster point of it.
-/

open Matrix Filter Topology
open Domains.Biology.Ecology.RockPaperScissors
open MathlibExt.Biology.Dynamics

namespace DomainsTest.Biology.Ecology.RockPaperScissorsHeteroclinic

private lemma ones_pos : ∀ i, (0 : ℝ) < ![1, 1, 1] i := fun i => by fin_cases i <;> norm_num

private lemma halves_pos : ∀ i, (0 : ℝ) < ![1 / 2, 1 / 2, 1 / 2] i := fun i => by
  fin_cases i <;> norm_num

/-! ### `a = (1, 1, 1)`, `b = (1/2, 1/2, 1/2)`: `det A = -7/8` -/

example : (rpsMatrix ![1, 1, 1] ![1 / 2, 1 / 2, 1 / 2]).det = -7 / 8 := by
  rw [det_rpsMatrix]
  norm_num

private lemma barycenter_interior : InInterior ![1 / 3, 1 / 3, 1 / 3] := by
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i <;> norm_num
  · norm_num [Fin.sum_univ_three]

private lemma rest_half :
    Replicator.IsRestPoint (fun y => rpsMatrix ![1, 1, 1] ![1 / 2, 1 / 2, 1 / 2] *ᵥ y)
      ![1 / 3, 1 / 3, 1 / 3] := by
  intro i
  fin_cases i <;>
    norm_num [Replicator.meanFitness, rpsMatrix, mulVec, dotProduct, Fin.sum_univ_three]

-- The rate of decrease of `V` at `(1/2, 1/4, 1/4)` is `-1/96`: there `u = (7/4, 7/4, 7/4)`,
-- `T(x) = x`, `T(n) = (1/3, 1/3, 1/3)`, `∑ⱼ xⱼ / uⱼ = 4/7` and `∑ᵢ (T(x)ᵢ - T(n)ᵢ)² = 1/24`.
example : lyapunovRate ![1, 1, 1] ![1 / 2, 1 / 2, 1 / 2] ![1 / 2, 1 / 4, 1 / 4] = -1 / 96 := by
  norm_num [lyapunovRate, det_rpsMatrix, lyapunovPoint, lyapunovWeight, restWeight,
    Fin.sum_univ_three]

-- The replicator velocity at the midpoint `(1/2, 1/2, 0)` of the edge `x₃ = 0` is
-- `(-3/16, 3/16, 0)`: the payoffs are `(-1/2, 1/4, -1/4)` and the mean payoff is `-1/8`.
example : (fun i => ![1 / 2, 1 / 2, 0] i *
    ((rpsMatrix ![1, 1, 1] ![1 / 2, 1 / 2, 1 / 2] *ᵥ ![1 / 2, 1 / 2, 0]) i -
      Replicator.meanFitness (fun y => rpsMatrix ![1, 1, 1] ![1 / 2, 1 / 2, 1 / 2] *ᵥ y)
        ![1 / 2, 1 / 2, 0])) = (![-3 / 16, 3 / 16, 0] : Fin 3 → ℝ) := by
  ext i
  fin_cases i <;>
    norm_num [Replicator.meanFitness, rpsMatrix, mulVec, dotProduct, Fin.sum_univ_three]

-- At the vertex `e₁`, strategy 2 has payoff advantage `b₁ = 1/2` and strategy 3 has `-a₁ = -1`.
example : (rpsMatrix ![1, 1, 1] ![1 / 2, 1 / 2, 1 / 2] *ᵥ ![1, 0, 0]) 1 -
    (rpsMatrix ![1, 1, 1] ![1 / 2, 1 / 2, 1 / 2] *ᵥ ![1, 0, 0]) 0 = 1 / 2 := by
  norm_num [rpsMatrix, mulVec, dotProduct, Fin.sum_univ_three]

example : (rpsMatrix ![1, 1, 1] ![1 / 2, 1 / 2, 1 / 2] *ᵥ ![1, 0, 0]) 2 -
    (rpsMatrix ![1, 1, 1] ![1 / 2, 1 / 2, 1 / 2] *ᵥ ![1, 0, 0]) 0 = -1 := by
  norm_num [rpsMatrix, mulVec, dotProduct, Fin.sum_univ_three]

private lemma start_interior : InInterior ![1 / 2, 1 / 4, 1 / 4] := by
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i <;> norm_num
  · norm_num [Fin.sum_univ_three]

private lemma mixed_of_nonneg {q : Fin 3 → ℝ} (h0 : ∀ i, 0 ≤ q i) (h1 : ∑ i, q i = 1) :
    MathlibExt.Biology.Dynamics.AsymmetricESS.IsMixed q := ⟨h0, h1⟩

-- A solution starting at `(1/2, 1/4, 1/4)`: its frequencies' product tends to `0`, and `e₁`,
-- `(1/2, 1/2, 0)` and `(0, 1/4, 3/4)` are cluster points.
example : ∃ x : ℝ → Fin 3 → ℝ,
    Replicator.IsSolution (fun y => rpsMatrix ![1, 1, 1] ![1 / 2, 1 / 2, 1 / 2] *ᵥ y) x ∧
      x 0 = ![1 / 2, 1 / 4, 1 / 4] ∧ Tendsto (fun t => ∏ i, x t i) atTop (𝓝 0) ∧
      MapClusterPt ![1, 0, 0] atTop x ∧ MapClusterPt ![1 / 2, 1 / 2, 0] atTop x ∧
      MapClusterPt ![0, 1 / 4, 3 / 4] atTop x := by
  obtain ⟨x, hx0, hx⟩ := Replicator.exists_isSolution_mulVec
    (rpsMatrix ![1, 1, 1] ![1 / 2, 1 / 2, 1 / 2])
    (x₀ := ![1 / 2, 1 / 4, 1 / 4]) ⟨fun i => (start_interior.1 i).le, start_interior.2⟩
  have hne : x 0 ≠ ![1 / 3, 1 / 3, 1 / 3] := by
    rw [hx0]
    intro h
    have := congrFun h 0
    norm_num at this
  obtain ⟨hprod, hclus⟩ := omegaLimit_heteroclinic_of_det_neg _ _ ones_pos halves_pos
    (by rw [det_rpsMatrix]; norm_num) _ barycenter_interior rest_half x hx (hx0 ▸ start_interior)
    hne
  refine ⟨x, hx, hx0, hprod, hclus _ ⟨mixed_of_nonneg ?_ ?_, 1, ?_⟩,
    hclus _ ⟨mixed_of_nonneg ?_ ?_, 2, ?_⟩, hclus _ ⟨mixed_of_nonneg ?_ ?_, 0, ?_⟩⟩ <;>
    first
    | (intro i; fin_cases i <;> norm_num)
    | norm_num [Fin.sum_univ_three]

/-! ### `a = (1, 2, 3)`, `b = (1, 1, 1)`: `det A = -5` -/

example : (rpsMatrix ![1, 2, 3] ![1, 1, 1]).det = -5 := by
  rw [det_rpsMatrix]
  norm_num

private lemma z_interior : InInterior ![1 / 2, 1 / 4, 1 / 4] := start_interior

-- Every payoff at `z = (1/2, 1/4, 1/4)` is `-1/4`, so `z` is the interior rest point.
example :
    rpsMatrix ![1, 2, 3] ![1, 1, 1] *ᵥ ![1 / 2, 1 / 4, 1 / 4] = ![-1 / 4, -1 / 4, -1 / 4] := by
  ext i
  fin_cases i <;> norm_num [rpsMatrix, mulVec, dotProduct, Fin.sum_univ_three]

private lemma rest_z :
    Replicator.IsRestPoint (fun y => rpsMatrix ![1, 2, 3] ![1, 1, 1] *ᵥ y)
      ![1 / 2, 1 / 4, 1 / 4] := by
  intro i
  fin_cases i <;>
    norm_num [Replicator.meanFitness, rpsMatrix, mulVec, dotProduct, Fin.sum_univ_three]

private lemma onetwothree_pos : ∀ i, (0 : ℝ) < ![1, 2, 3] i := fun i => by
  fin_cases i <;> norm_num

-- A solution starting at the barycenter: every point of the boundary is a cluster point.
example : ∃ x : ℝ → Fin 3 → ℝ,
    Replicator.IsSolution (fun y => rpsMatrix ![1, 2, 3] ![1, 1, 1] *ᵥ y) x ∧
      x 0 = ![1 / 3, 1 / 3, 1 / 3] ∧ ∀ q, InBoundary q → MapClusterPt q atTop x := by
  obtain ⟨x, hx0, hx⟩ := Replicator.exists_isSolution_mulVec (rpsMatrix ![1, 2, 3] ![1, 1, 1])
    (x₀ := ![1 / 3, 1 / 3, 1 / 3])
    ⟨fun i => (barycenter_interior.1 i).le, barycenter_interior.2⟩
  have hne : x 0 ≠ ![1 / 2, 1 / 4, 1 / 4] := by
    rw [hx0]
    intro h
    have := congrFun h 0
    norm_num at this
  exact ⟨x, hx, hx0, (omegaLimit_heteroclinic_of_det_neg _ _ onetwothree_pos ones_pos
    (by rw [det_rpsMatrix]; norm_num) _ z_interior rest_z x hx (hx0 ▸ barycenter_interior)
    hne).2⟩

end DomainsTest.Biology.Ecology.RockPaperScissorsHeteroclinic
