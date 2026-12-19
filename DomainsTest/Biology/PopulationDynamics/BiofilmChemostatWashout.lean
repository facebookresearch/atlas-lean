/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationDynamics.BiofilmChemostatWashout
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

@[expose] public section

open BiofilmChemostat Filter
open scoped Topology

-- Physical and rescaled time give different velocities below capacity.
example : physicalField 2 1 1 id id ![1, 1, 1] = ![-2, -1, 1] := by
  funext i; fin_cases i <;> norm_num [physicalField]

example : rescaledField 2 1 1 id id ![1, 1, 1] = ![-1, -(1 / 2), 1 / 2] := by
  funext i; fin_cases i <;> norm_num [rescaledField]

-- The entire face w=c is invariant, not stationary: nutrient and suspended biomass move.
example : rescaledField 2 1 1 id id ![0, 3, 2] = ![1, -3, 0] := by
  funext i; fin_cases i <;> norm_num [rescaledField]

-- The public counterexample rules out every finite clock limit for the same trajectory.
example : ∃ x : ℝ → Fin 3 → ℝ, x 0 = ![99/100, 1/100, 99/100] ∧
    (∀ t ≥ 0, HasDerivAt x (rescaledField 1 6 1 id id (x t)) t ∧ 0 < 1 - x t 2) ∧
    Tendsto x atTop (𝓝 ![1, 0, 1]) ∧
    ¬ ∃ L : ℝ, Tendsto (fun t : ℝ ↦ ∫ s in 0..t, 1 - x s 2) atTop (𝓝 L) := by
  obtain ⟨x, hx, hx', hlim, hclock⟩ := critical_orbit_infinite_clock
  refine ⟨x, hx, hx', hlim, ?_⟩
  rintro ⟨L, hL⟩
  have hu := hL (Iio_mem_nhds (lt_add_of_pos_right L zero_lt_one))
  obtain ⟨t, hlo, hhi⟩ := ((hclock.eventually_ge_atTop (L + 1)).and hu).exists
  exact (not_lt_of_ge hlo) hhi
