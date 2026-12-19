/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.SeasonalSIRS
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Tests for the seasonally forced SIRS model with vital dynamics

* With `b₀ = 4`, `b₁ = 1/2` and `φ = 0`, the transmission rate is `6` at `t = 0` and `2` at
  `t = 1/2`: the forcing peaks at the start of the year and is lowest half a year later.
* The constant path at the disease-free state `(N, 0, 0)` solves the model (forced or not), and
  it keeps the total `N`.
* Without forcing, `N = 9`, `μ = ν = γ = 1` and `b₀ = 4` give `𝓡₀ = 2`, and the endemic
  equilibrium is `(9/2, 3, 3/2)`, whose total is `N = 9`; it is the only equilibrium with `I > 0`.
-/

namespace DomainsTest.Biology.Epidemiology.SeasonalSIRS

open Domains.Biology.Epidemiology.SeasonalSIRS Real

/-- A forced instance: `N = 9`, `μ = ν = γ = 1`, `b₀ = 4`, `b₁ = 1/2`, `φ = 0`. -/
noncomputable def forced : Params where
  N := 9
  mu := 1
  nu := 1
  gamma := 1
  b0 := 4
  b1 := 1 / 2
  phi := 0
  N_pos := by norm_num
  mu_pos := by norm_num
  nu_pos := by norm_num
  gamma_nonneg := by norm_num
  b0_pos := by norm_num
  b1_nonneg := by norm_num
  b1_lt_one := by norm_num

/-- The unforced instance with the same rates and `b₁ = 0`. -/
noncomputable def unforced : Params where
  N := 9
  mu := 1
  nu := 1
  gamma := 1
  b0 := 4
  b1 := 0
  phi := 0
  N_pos := by norm_num
  mu_pos := by norm_num
  nu_pos := by norm_num
  gamma_nonneg := by norm_num
  b0_pos := by norm_num
  b1_nonneg := by norm_num
  b1_lt_one := by norm_num

example : forced.beta 0 = 6 := by
  norm_num [Params.beta, forced]

example : forced.beta (1 / 2) = 2 := by
  have : 2 * π * (1 / 2) - 0 = π := by ring
  simp only [Params.beta, forced, this, Real.cos_pi]
  norm_num

/-- The constant path at the disease-free state solves the forced model. -/
example : forced.IsSolution fun _ => forced.diseaseFree := by
  intro t _
  rw [forced.field_diseaseFree t]
  exact hasDerivWithinAt_const _ _ _

example (t : ℝ) (ht : 0 ≤ t) :
    ((fun _ : ℝ => forced.diseaseFree) t).1 + ((fun _ : ℝ => forced.diseaseFree) t).2.1 +
      ((fun _ : ℝ => forced.diseaseFree) t).2.2 = forced.N := by
  have hsol : forced.IsSolution fun _ => forced.diseaseFree := by
    intro t _
    rw [forced.field_diseaseFree t]
    exact hasDerivWithinAt_const _ _ _
  exact hsol.total_eq (by simp [Params.diseaseFree]) t ht

example : unforced.R0 = 2 := by
  norm_num [Params.R0, unforced]

example : unforced.endemic = (9 / 2, 3, 3 / 2) := by
  norm_num [Params.endemic, Params.R0, unforced]

/-- The endemic equilibrium of the unforced instance, and its uniqueness among equilibria with
`I > 0`. -/
example : (∀ t, unforced.field t (9 / 2, 3, 3 / 2) = 0) ∧
    ∀ e : ℝ × ℝ × ℝ, (∀ t, unforced.field t e = 0) → 0 < e.2.1 → e = (9 / 2, 3, 3 / 2) := by
  have hR0 : 1 < unforced.R0 := by norm_num [Params.R0, unforced]
  have hend : unforced.endemic = (9 / 2, 3, 3 / 2) := by
    norm_num [Params.endemic, Params.R0, unforced]
  obtain ⟨-, hfield, huniq⟩ := unforced.endemic_unique rfl hR0
  rw [hend] at hfield huniq
  exact ⟨hfield, huniq⟩

end DomainsTest.Biology.Epidemiology.SeasonalSIRS
