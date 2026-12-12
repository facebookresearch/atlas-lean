/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.RossMacdonaldQuarantine

/-!
# Tests for the Ross–Macdonald model with quarantine

Witnesses for the declarations of `Domains.Biology.Epidemiology.RossMacdonaldQuarantine`.

With the parameters `a = b = c = γ = γ₁ = γ₂ = μ = H = V = 1`:

* the disease-free state `0` lies in `Ω` and is an equilibrium, so `0` is not endemic;
* `R₁₀ = R₀ = 1` for `θ = σ = 0` (no quarantine), and `R₁₀ = √5 / 2 ≤ R₀ = √6 / 2` for
  `θ = σ = 1 / 2`.

With the parameters of the source's Example 1 (`a = 3/20`, `b = 8/25`, `c = 43/100`, `γ = 1/55`,
`γ₁ = 1/2`, `γ₂ = 1/53`, `μ = 19/100`, `θ = 49/100`, `σ = 89/100`, `H = 10000`, `V = 50000`): the
parameters are in their ranges, `R₁₀ < 1` and the inequality of the backward bifurcation holds.
-/

open Domains.Biology.Epidemiology.RossMacdonaldQuarantine

namespace DomainsTest.Biology.Epidemiology.RossMacdonaldQuarantine

/-- Parameters `a = b = c = γ = γ₁ = γ₂ = μ = H = V = 1`, with the quarantine parameters
`θ` and `σ`. -/
def params (θ σ : ℝ) : Params := ⟨1, 1, 1, 1, 1, 1, 1, θ, σ, 1, 1⟩

/-- The parameters of Example 1 of the source. -/
noncomputable def example1 : Params :=
  ⟨3 / 20, 8 / 25, 43 / 100, 1 / 55, 1 / 2, 1 / 53, 19 / 100, 49 / 100, 89 / 100, 10000, 50000⟩

example (θ σ : ℝ) : (0 : Fin 3 → ℝ) ∈ (params θ σ).Omega := by
  simp [Params.Omega, params]

example (θ σ : ℝ) : (params θ σ).field 0 = 0 := by
  ext i
  fin_cases i <;> simp [Params.field, params]

example (θ σ : ℝ) : ¬ (params θ σ).IsEndemic 0 := fun h => h.2.2 rfl

example : (params 0 0).R₁₀ = 1 := by
  norm_num [Params.R₁₀, params]

example : (params 0 0).R₀ = 1 := by
  norm_num [Params.R₀, Params.R₁₀, params]

example : (params (1 / 2) (1 / 2)).R₁₀ = Real.sqrt 5 / 2 := by
  have h : (params (1 / 2) (1 / 2)).R₁₀ = Real.sqrt (5 / 4) := by
    norm_num [Params.R₁₀, params]
  rw [h, Real.sqrt_div (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]

example : (params (1 / 2) (1 / 2)).R₀ = Real.sqrt 6 / 2 := by
  have h : (params (1 / 2) (1 / 2)).R₀ = Real.sqrt (6 / 4) := by
    norm_num [Params.R₀, Params.R₁₀, params]
  rw [h, Real.sqrt_div (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]

example : (params (1 / 2) (1 / 2)).IsValid where
  a_pos := one_pos
  b_pos := one_pos
  c_pos := one_pos
  γ_pos := one_pos
  γ₁_pos := one_pos
  γ₂_pos := one_pos
  μ_pos := one_pos
  θ_mem := by norm_num [params]
  σ_mem := by norm_num [params]
  H_pos := one_pos
  V_pos := one_pos

example : (params (1 / 2) (1 / 2)).R₁₀ ≤ (params (1 / 2) (1 / 2)).R₀ :=
  Params.R₁₀_le_R₀ (p := params (1 / 2) (1 / 2))
    { a_pos := one_pos, b_pos := one_pos, c_pos := one_pos, γ_pos := one_pos,
      γ₁_pos := one_pos, γ₂_pos := one_pos, μ_pos := one_pos,
      θ_mem := by norm_num [params], σ_mem := by norm_num [params],
      H_pos := one_pos, V_pos := one_pos }

example : example1.IsValid where
  a_pos := by norm_num [example1]
  b_pos := by norm_num [example1]
  c_pos := by norm_num [example1]
  γ_pos := by norm_num [example1]
  γ₁_pos := by norm_num [example1]
  γ₂_pos := by norm_num [example1]
  μ_pos := by norm_num [example1]
  θ_mem := by norm_num [example1]
  σ_mem := by norm_num [example1]
  H_pos := by norm_num [example1]
  V_pos := by norm_num [example1]

/-- The inequality of the backward bifurcation of Theorem 3 holds in Example 1. -/
example : example1.a * example1.c * (example1.θ * example1.γ₁ * (1 - example1.σ) + example1.γ₂) +
    example1.μ * (example1.θ * example1.γ₁ * (1 - 2 * example1.σ) + example1.γ₂) < 0 := by
  norm_num [example1]

example : example1.R₁₀ < 1 := by
  refine (Real.sqrt_lt' one_pos).2 ?_
  norm_num [Params.R₁₀, example1]

end DomainsTest.Biology.Epidemiology.RossMacdonaldQuarantine
