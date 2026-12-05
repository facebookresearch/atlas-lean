/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.HostPathogenCoevolution.SingularStrategies
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.NormNum

/-!
# Tests for host–pathogen coevolution

All tests use `m₀ = m₁ = 1` and apply `Params.coevolution_singularStrategies`.

* With `b = 3`, `α = 1` and `β = 4` (constant rates), `R₀ = 2`, and every solution with
  `S(0), I(0) > 0` converges to `(S*, I*) = (3/4, 1/4)`.
* With `b = 3`, `α = 1` and `β = 2`, `R₀ = 1`: there is no equilibrium with `S, I > 0`.
* With `b(x) = 3 + x`, `α = 1` and `β = 4`, the resident `x₁ = x₂ = 0` has `R₀ = 2` and selection
  gradient `g₁ = 1 ≠ 0`, and a mutant host `y₁` has fitness `f₁(y₁; 0, 0) = y₁`; so every nearby
  mutant `y₁ > 0` replaces the resident, and the resident cannot invade back.
* With `b(x) = 10 + x`, `α = 1` and `β(z) = 1 + z`, host strains `x₁₁ = 0`, `x₁₂ = 1` and
  pathogen `x₂ = 0` have the equilibrium `(S₁*, S₂*, I*) = (4, 3, 1)`, and every solution with
  positive initial densities converges to it.
-/

namespace DomainsTest.Biology.Ecology.HostPathogenCoevolution

open Filter Topology
open Domains.Biology.Ecology.HostPathogenCoevolution

/-! ### Global stability of the endemic equilibrium -/

-- `b = 3`, `α = 1`, `β = 4`, `m₀ = m₁ = 1`.
private def p₁ : Params where
  b := fun _ => 3
  α := fun _ => 1
  β := fun _ => 4
  m₀ := 1
  m₁ := 1
  m₀_pos := one_pos
  m₁_pos := one_pos

example : p₁.R0 0 0 = 2 := by norm_num [Params.R0, p₁]

example (S I : ℝ → ℝ) (h : p₁.IsSolution 0 0 S I) (hS : 0 < S 0) (hI : 0 < I 0) :
    Tendsto (fun t => (S t, I t)) atTop (𝓝 (3 / 4, 1 / 4)) := by
  have hS' : p₁.endemicS 0 0 = 3 / 4 := by norm_num [Params.endemicS, p₁]
  have hI' : p₁.endemicI 0 0 = 1 / 4 := by norm_num [Params.endemicI, p₁]
  have := ((Params.coevolution_singularStrategies.1 p₁ 0 0 (by norm_num [p₁])
    (by norm_num [p₁]) (by norm_num [p₁])).2 (by norm_num [Params.R0, p₁])).2 S I h hS hI
  rwa [hS', hI'] at this

/-! ### No endemic equilibrium at `R₀ = 1` -/

-- `b = 3`, `α = 1`, `β = 2`, `m₀ = m₁ = 1`.
private def p₂ : Params where
  b := fun _ => 3
  α := fun _ => 1
  β := fun _ => 2
  m₀ := 1
  m₁ := 1
  m₀_pos := one_pos
  m₁_pos := one_pos

example : ¬ ∃ S I : ℝ, 0 < S ∧ 0 < I ∧
    p₂.b 0 * S - p₂.β (0 - 0) * S * I - p₂.mortality (S + I) * S = 0 ∧
    p₂.β (0 - 0) * S * I - p₂.α 0 * I - p₂.mortality (S + I) * I = 0 := by
  rw [((Params.coevolution_singularStrategies.1 p₂ 0 0 (by norm_num [p₂]) (by norm_num [p₂])
    (by norm_num [p₂])).1.2.2.1)]
  norm_num [Params.R0, p₂]

/-! ### Invasion implies substitution -/

-- `b(x) = 3 + x`, `α = 1`, `β = 4`, `m₀ = m₁ = 1`.
private def p₃ : Params where
  b := fun x => 3 + x
  α := fun _ => 1
  β := fun _ => 4
  m₀ := 1
  m₁ := 1
  m₀_pos := one_pos
  m₁_pos := one_pos

private theorem p₃_hostFitness (y : ℝ) : p₃.hostFitness y 0 0 = y := by
  norm_num [Params.hostFitness, Params.endemicS, Params.endemicI, Params.mortality, p₃]
  ring

private theorem p₃_hostGradient : p₃.hostGradient 0 0 = 1 := by
  rw [Params.hostGradient_eq (P := p₃)
    (show DifferentiableAt ℝ (fun x : ℝ => 3 + x) 0 by fun_prop)
    (show DifferentiableAt ℝ (fun _ : ℝ => (4 : ℝ)) (0 - 0) by fun_prop)]
  have h1 : deriv p₃.b 0 = 1 := by
    have : HasDerivAt p₃.b 1 0 := by
      simpa [p₃] using (hasDerivAt_id (0 : ℝ)).const_add 3
    exact this.deriv
  have h2 : deriv p₃.β (0 - 0) = 0 := by simp [p₃]
  rw [h1, h2]
  ring

-- A mutant host with a slightly larger resistance invades and replaces the resident.
example : ∃ y₁ > 0, p₃.hostFitness 0 y₁ 0 < 0 ∧ 0 < p₃.hostFitness y₁ 0 0 ∧
    ∀ S₁ S₂ I : ℝ → ℝ, p₃.IsSolutionTwoHosts 0 y₁ 0 S₁ S₂ I →
      0 ≤ S₁ 0 → 0 < S₂ 0 → 0 < I 0 →
      Tendsto (fun t => (S₁ t, S₂ t, I t)) atTop
        (𝓝 (0, p₃.endemicS y₁ 0, p₃.endemicI y₁ 0)) := by
  obtain ⟨δ, hδ, h⟩ := (Params.coevolution_singularStrategies.2.1 p₃ 0 0
    (show ContDiffAt ℝ 1 (fun x : ℝ => 3 + x) 0 from ContDiffAt.add contDiffAt_const contDiffAt_id)
    (show ContDiffAt ℝ 1 (fun _ : ℝ => (1 : ℝ)) 0 from contDiffAt_const)
    (show ContDiffAt ℝ 1 (fun _ : ℝ => (4 : ℝ)) (0 - 0) from contDiffAt_const) (by norm_num [p₃])
    (by norm_num [p₃]) (by norm_num [p₃]) (by norm_num [Params.R0, p₃])).1
    (by rw [p₃_hostGradient]; norm_num)
  have hy : 0 < p₃.hostFitness (δ / 2) 0 0 := by rw [p₃_hostFitness]; positivity
  obtain ⟨-, hf, -, hconv⟩ := h (δ / 2) (by rw [sub_zero, abs_of_pos (by positivity)]; positivity)
    (by rw [sub_zero, abs_of_pos (by positivity)]; linarith) hy
  exact ⟨δ / 2, by positivity, hf, hy, hconv⟩

/-! ### Two host strains -/

-- `b(x) = 10 + x`, `α = 1`, `β(z) = 1 + z`, `m₀ = m₁ = 1`.
private def p₄ : Params where
  b := fun x => 10 + x
  α := fun _ => 1
  β := fun z => 1 + z
  m₀ := 1
  m₁ := 1
  m₀_pos := one_pos
  m₁_pos := one_pos

example (S₁ S₂ I : ℝ → ℝ) (h : p₄.IsSolutionTwoHosts 0 1 0 S₁ S₂ I) (h₁ : 0 < S₁ 0)
    (h₂ : 0 < S₂ 0) (h₃ : 0 < I 0) :
    Tendsto (fun t => (S₁ t, S₂ t, I t)) atTop (𝓝 (4, 3, 1)) :=
  (Params.coevolution_singularStrategies.2.2.2.2.1 p₄ 0 1 0 4 3 1 (by norm_num [p₄])
    (by norm_num [p₄]) (by norm_num [p₄]) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Params.mortality, p₄]) (by norm_num [Params.mortality, p₄])
    (by norm_num [Params.mortality, p₄])).2 S₁ S₂ I h h₁ h₂ h₃

end DomainsTest.Biology.Ecology.HostPathogenCoevolution
