/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.DualFearSIP
import MathlibExt.LinearAlgebra.Matrix.RouthHurwitzFinThree
import Mathlib.Tactic.NormNum

/-!
# Tests for the dual-fear SIP model

* With the parameters of the source's Figure 1 (`b₀ = 8`, `K = 4`, `a₀ = 1/2`, `d₀ = 7/10`,
  `r = 1/2`, `e₀ = 4`, `a₁ = 2/5`, `d₁ = 7/10`, `a₂ = 4/5`, `d₂ = 2/5`, `d₃ = 1/2`, `k₁ = 1/10`,
  `k₂ = 1`), `d₂ ≤ d₀` and `d₃ ≤ d₁`, so the total density of a solution with nonnegative initial
  densities is eventually at most `M + 1` with `M = b₀ K / (4 min (a₀, a₁, a₂)) = 20`.
* With `b₀ = 2`, `K = 2`, `a₀ = 1`, `e₀ = 1/2`, `a₁ = 1`, `d₂ = 1/2`, `a₂ = 1` (and the other
  parameters equal to `1`, `r = 1/2`), `E₁ = (1, 0, 0)`; both stability conditions hold, so `E₁`
  is locally exponentially stable. The Jacobian matrix at `E₁` has characteristic polynomial
  `λ³ + 2 λ² + (5/4) λ + 1/4`, which satisfies the Routh–Hurwitz conditions, so the general
  criterion gives the same conclusion.
* The vector field is not `C¹` at the extinction state.
-/

namespace DomainsTest.Biology.Ecology.DualFearSIP

open Filter Topology
open Domains.Biology.Ecology.DualFearSIP

/-! ### Boundedness with the parameters of the source's Figure 1 -/

private noncomputable def p₁ : Params where
  b₀ := 8
  K := 4
  a₀ := 1 / 2
  a₁ := 2 / 5
  a₂ := 4 / 5
  e₀ := 4
  d₀ := 7 / 10
  d₁ := 7 / 10
  d₂ := 2 / 5
  d₃ := 1 / 2
  r := 1 / 2
  k₁ := 1 / 10
  k₂ := 1
  b₀_pos := by norm_num
  K_pos := by norm_num
  a₀_pos := by norm_num
  a₁_pos := by norm_num
  a₂_pos := by norm_num
  e₀_pos := by norm_num
  d₀_pos := by norm_num
  d₁_pos := by norm_num
  d₂_pos := by norm_num
  d₃_pos := by norm_num
  r_pos := by norm_num
  r_lt_one := by norm_num
  k₁_pos := by norm_num
  k₂_pos := by norm_num

example : p₁.b₀ * p₁.K / (4 * min p₁.a₀ (min p₁.a₁ p₁.a₂)) = 20 := by
  norm_num [p₁]

example (z : ℝ → Fin 3 → ℝ) (hz : p₁.IsSolution z) (h0 : ∀ i, 0 ≤ z 0 i) :
    ∀ᶠ t in atTop, z t 0 + z t 1 + z t 2 ≤ 20 + 1 := by
  have h := (hz.sum_le (by norm_num [p₁]) (by norm_num [p₁]) h0).2 1 one_pos
  have hM : p₁.b₀ * p₁.K / (4 * min p₁.a₀ (min p₁.a₁ p₁.a₂)) = 20 := by norm_num [p₁]
  rwa [hM] at h

example (z : ℝ → Fin 3 → ℝ) (hz : p₁.IsSolution z) (h0 : ∀ i, 0 ≤ z 0 i) {t : ℝ}
    (ht : 0 ≤ t) : 0 ≤ z t 0 :=
  hz.nonneg h0 ht 0

/-! ### A stable susceptible-only equilibrium -/

private noncomputable def p₂ : Params where
  b₀ := 2
  K := 2
  a₀ := 1
  a₁ := 1
  a₂ := 1
  e₀ := 1 / 2
  d₀ := 1
  d₁ := 1
  d₂ := 1 / 2
  d₃ := 1
  r := 1 / 2
  k₁ := 1
  k₂ := 1
  b₀_pos := by norm_num
  K_pos := by norm_num
  a₀_pos := by norm_num
  a₁_pos := by norm_num
  a₂_pos := by norm_num
  e₀_pos := by norm_num
  d₀_pos := by norm_num
  d₁_pos := by norm_num
  d₂_pos := by norm_num
  d₃_pos := by norm_num
  r_pos := by norm_num
  r_lt_one := by norm_num
  k₁_pos := by norm_num
  k₂_pos := by norm_num

private theorem E₁_eq : (![p₂.K * (1 - p₂.a₀ / p₂.b₀), 0, 0] : Fin 3 → ℝ) = ![1, 0, 0] := by
  norm_num [p₂]

example : MathlibExt.Analysis.ODE.IsLocallyExponentiallyStable p₂.field ![1, 0, 0] := by
  have h := ((p₂.susceptibleOnly (by norm_num [p₂])).2.2 (by norm_num [p₂])
    (by norm_num [p₂])).1
  rwa [E₁_eq] at h

-- The Jacobian matrix at `E₁` and the coefficients of its characteristic polynomial.
private theorem jacobian_E₁ :
    p₂.jacobian ![1, 0, 0] = !![-1, -3 / 2, -2; 0, -1 / 2, 0; 0, 0, -1 / 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Params.jacobian, Params.jacobianAt, p₂]

private theorem coeff_E₁ : (p₂.jacobian ![1, 0, 0]).charpoly.coeff 2 = 2 ∧
    (p₂.jacobian ![1, 0, 0]).charpoly.coeff 1 = 5 / 4 ∧
    (p₂.jacobian ![1, 0, 0]).charpoly.coeff 0 = 1 / 4 := by
  obtain ⟨h2, h1, h0⟩ := Matrix.charpoly_coeff_fin_three (p₂.jacobian ![1, 0, 0])
  rw [h2, h1, h0, jacobian_E₁]
  norm_num [Matrix.trace_fin_three, Matrix.det_fin_three]

example : MathlibExt.Analysis.ODE.IsLocallyExponentiallyStable p₂.field ![1, 0, 0] := by
  have heq : p₂.field ![1, 0, 0] = 0 := by
    rw [← E₁_eq]
    exact (p₂.susceptibleOnly (by norm_num [p₂])).2.1
  obtain ⟨h2, h1, h0⟩ := coeff_E₁
  refine (p₂.stable_of_routhHurwitz (by norm_num) (by norm_num) heq ?_ ?_ ?_).1 <;>
    norm_num [h2, h1, h0]

/-! ### The extinction state -/

example : ¬ ContDiffAt ℝ 1 p₂.field 0 :=
  p₂.not_contDiffAt_extinction.2

end DomainsTest.Biology.Ecology.DualFearSIP
