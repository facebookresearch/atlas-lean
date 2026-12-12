/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.PathDiffusionDecay
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-!
# Tests for the exponential decay of a weighted diffusion on a path

On two sites with unit weights and conductances and masses `x i = i`, the fluxes are
`J 1 = -1`, `J 2 = 1 - 2 = -1` and `J 3 = 0`, the energy identity reads
`1 · (-1 - (-1)) + 2 · (-1 - 0) = -((-1)² + (-1)²) = -2`, and the Hardy inequality reads
`1 + 4 ≤ 2 · 2 · 2`. On one site with unit weight and conductance the diffusion is `x' = -x`, so
`x(t) = e^{-t}` is a solution, and the rate is `c = 1`.
-/

@[expose] public section

set_option autoImplicit false

open Finset Real MathlibExt.Analysis.ODE.PathDiffusion

namespace MathlibExtTest.Analysis.ODE.PathDiffusionDecay

/-- The flux into site `1` for masses `x i = i` on two unit sites. -/
example : pathFlux 2 (fun _ => 1) (fun _ => 1) (fun i => (i : ℝ)) 1 = -1 := by
  norm_num [pathFlux]

/-- The flux into site `2` for masses `x i = i` on two unit sites. -/
example : pathFlux 2 (fun _ => 1) (fun _ => 1) (fun i => (i : ℝ)) 2 = -1 := by
  norm_num [pathFlux]

/-- No flux leaves the last site. -/
example : pathFlux 2 (fun _ => 1) (fun _ => 1) (fun i => (i : ℝ)) 3 = 0 := by
  norm_num [pathFlux]

/-- The energy identity on two unit sites with masses `x i = i`: both sides equal `-2`. -/
example : ∑ i ∈ Icc (1 : ℕ) 2, (i : ℝ) / 1 *
      (pathFlux 2 (fun _ => 1) (fun _ => 1) (fun i => (i : ℝ)) i -
        pathFlux 2 (fun _ => 1) (fun _ => 1) (fun i => (i : ℝ)) (i + 1)) = -2 := by
  rw [sum_div_mul_pathFlux_sub 2 (fun _ => 1) (fun _ => 1) (fun i => (i : ℝ))
    fun _ _ => one_ne_zero]
  norm_num [pathFlux, sum_Icc_succ_top]

/-- The Hardy inequality for `g i = i` on two unit sites: `1 + 4 ≤ 2 · 2 · 2`. -/
example : ∑ i ∈ Icc (1 : ℕ) 2, (1 : ℝ) * (i : ℝ) ^ 2 ≤
    (∑ _i ∈ Icc (1 : ℕ) 2, (1 : ℝ)) * (∑ _k ∈ Icc (1 : ℕ) 2, (1 : ℝ) / 1) *
      ∑ k ∈ Icc (1 : ℕ) 2, (1 : ℝ) * ((k : ℝ) - ((k - 1 : ℕ) : ℝ)) ^ 2 :=
  sum_mul_sq_le_mul_sum_mul_sub_sq (w := fun _ => 1) (a := fun _ => 1) (g := fun i => (i : ℝ))
    (fun _ _ => zero_le_one) (fun _ _ => zero_lt_one) (by simp)

/-- On one unit site, `x(t) = e^{-t}` solves `x' = J 1 - J 2 = -x`, and the decay bound holds
with the rate `c = 1`. -/
example (t : ℝ) (ht : 0 ≤ t) : exp (-t) ^ 2 ≤ exp (-(2 * 1) * t) * exp (-0) ^ 2 := by
  have hx : ∀ s, 0 ≤ s → ∀ i ∈ Icc 1 1, HasDerivWithinAt (fun s => (fun s (_ : ℕ) => exp (-s)) s i)
      (pathFlux 1 (fun _ => 1) (fun _ => 1) ((fun s (_ : ℕ) => exp (-s)) s) i -
        pathFlux 1 (fun _ => 1) (fun _ => 1) ((fun s (_ : ℕ) => exp (-s)) s) (i + 1))
      (Set.Ici 0) s := by
    intro s _ i hi
    obtain rfl : i = 1 := by simpa using hi
    have h := ((hasDerivAt_neg s).exp).hasDerivWithinAt (s := Set.Ici 0)
    convert h using 1
    norm_num [pathFlux]
  have h := (pathDiffusion_decay (w := fun _ => 1) (a := fun _ => 1) (fun _ _ => zero_lt_one)
    (fun _ _ => zero_lt_one) hx ht).1
  simpa using h

end MathlibExtTest.Analysis.ODE.PathDiffusionDecay
