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

Witnesses for the declarations of `Domains.Biology.Epidemiology.RossMacdonaldQuarantine` with the
parameters `a = b = c = γ = γ₁ = γ₂ = μ = H = V = 1`:

* the disease-free state `0` lies in `Ω` and is an equilibrium, so `0` is not endemic;
* `R₁₀ = R₀ = 1` for `θ = σ = 0` (no quarantine), and `R₁₀ = 5/4 ≤ R₀ = 3/2` for `θ = σ = 1/2`.
-/

open Domains.Biology.Epidemiology.RossMacdonaldQuarantine

namespace DomainsTest.Biology.Epidemiology.RossMacdonaldQuarantine

/-- Parameters `a = b = c = γ = γ₁ = γ₂ = μ = H = V = 1`, with the quarantine parameters
`θ` and `σ`. -/
def params (θ σ : ℝ) : Params := ⟨1, 1, 1, 1, 1, 1, 1, θ, σ, 1, 1⟩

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

example : (params (1 / 2) (1 / 2)).R₁₀ = 5 / 4 := by
  norm_num [Params.R₁₀, params]

example : (params (1 / 2) (1 / 2)).R₀ = 3 / 2 := by
  norm_num [Params.R₀, Params.R₁₀, params]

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

end DomainsTest.Biology.Epidemiology.RossMacdonaldQuarantine
