/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationDynamics.OncolyticVirusContinuumLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Tests for the on-lattice oncolytic virus model: the logistic growth vanishes at the
carrying capacity, the movement weights behave as the source describes, a spatially uniform
state has no net movement, and the one-step updates then reduce to the well-mixed recursion. -/

namespace DomainsTest.Biology.PopulationDynamics.OncolyticVirusContinuumLimit

open Domains.Biology.PopulationDynamics.OncolyticVirusContinuumLimit

variable (m : Params)

/-- The logistic growth vanishes at the carrying capacity, which is the homeostatic
pressure. -/
example : m.growth m.K = 0 := by
  rw [Params.growth, div_self m.capacity_pos.ne', sub_self, mul_zero]

/-- Below the carrying capacity the growth is positive, so cells reproduce. -/
example (ρ : ℝ) (h : ρ < m.K) : 0 < m.growth ρ := by
  have : ρ / m.K < 1 := (div_lt_one m.capacity_pos).2 h
  exact mul_pos m.duplication_pos (by linarith)

/-- Above the carrying capacity the growth is negative, so cells die. -/
example (ρ : ℝ) (h : m.K < ρ) : m.growth ρ < 0 := by
  have : 1 < ρ / m.K := (one_lt_div m.capacity_pos).2 h
  exact mul_neg_of_pos_of_neg m.duplication_pos (by linarith)

/-- Pressure-driven movement is one-way: a cell never moves towards a site of higher
pressure. -/
example (θ ρ ρ' : ℝ) (h : ρ ≤ ρ') : m.pressureWeight θ ρ ρ' = 0 := by
  rw [Params.pressureWeight, max_eq_right (by linarith), mul_zero, zero_div]

/-- At the homeostatic pressure, a cell beside empty sites moves with probability
$\theta/2$ under either rule. -/
example (θ : ℝ) : m.pressureWeight θ m.K 0 = Params.undirectedWeight θ m.K 0 := by
  rw [Params.pressureWeight, Params.undirectedWeight, sub_zero,
    max_eq_left m.capacity_pos.le, mul_comm θ m.K, mul_comm (2 : ℝ) m.K,
    mul_div_mul_left _ _ m.capacity_pos.ne']

/-- A spatially uniform state loses as many cells to its neighbours as it gains, under the
unbiased walk. -/
example (θ c ρ : ℝ) : moved (Params.undirectedWeight θ) c c c ρ ρ ρ = c := by
  rw [moved, Params.undirectedWeight]
  ring

/-- A spatially uniform state has no movement at all under the pressure-driven rule. -/
example (θ c ρ : ℝ) : moved (m.pressureWeight θ) c c c ρ ρ ρ = c := by
  rw [moved, Params.pressureWeight, sub_self, max_self, mul_zero, zero_div]
  ring

/-- On a spatially uniform state the update of the uninfected cells is the well-mixed
recursion $u' = u(1 + \tau G(u + i))(1 - \tau\beta i/K)$. -/
example (θ τ u i : ℝ) :
    uNext m (Params.undirectedWeight θ) τ u u u i i i =
      u * (1 + τ * m.growth (u + i)) * (1 - τ * m.β * i / m.K) := by
  rw [uNext, moved, Params.undirectedWeight]
  ring

/-- On a spatially uniform state the update of the infected cells is the well-mixed
recursion $i' = i(1 - \tau q) + \tau\beta i u(1 + \tau G(u + i))/K$. -/
example (θu θi τ u i : ℝ) :
    iNext m (Params.undirectedWeight θu) (Params.undirectedWeight θi) τ u u u i i i =
      i * (1 - τ * m.q) + τ * m.β * i / m.K * (1 + τ * m.growth (u + i)) * u := by
  rw [iNext, moved, moved, Params.undirectedWeight, Params.undirectedWeight]
  ring

/-- With no infection present the uninfected cells follow the logistic recursion alone. -/
example (θ τ u : ℝ) :
    uNext m (Params.undirectedWeight θ) τ u u u 0 0 0 = u * (1 + τ * m.growth u) := by
  rw [uNext, moved, Params.undirectedWeight]
  simp only [mul_zero, zero_div, sub_zero, add_zero, mul_one]
  ring

/-- With no infection present no cell becomes infected. -/
example (θu θi τ u : ℝ) :
    iNext m (Params.undirectedWeight θu) (Params.undirectedWeight θi) τ u u u 0 0 0 = 0 := by
  rw [iNext, moved, moved, Params.undirectedWeight, Params.undirectedWeight]
  simp

/-- In the plane a uniform state also stays put under the unbiased four-neighbour walk. -/
example (θ c ρ : ℝ) :
    moved2D (Params.undirectedWeight2D θ) (fun _ => c) c (fun _ => ρ) ρ = c := by
  rw [moved2D, Params.undirectedWeight2D]
  simp [Finset.sum_const]
  ring

end DomainsTest.Biology.PopulationDynamics.OncolyticVirusContinuumLimit
