/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.ActiveControlNetworkSIS
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Tests for the network actively controlled SIS model

Witnesses for the definitions of `Domains.Biology.Epidemiology.ActiveControlNetworkSIS` for one
population (`N = 1`, `A = Â = (1)`, `δ = 1`, `τ_s = 1`) with the contact response
`α(p) = 2/5 + (3/5) p`:

* the vector field is `ṗ = (1 - p) β̄ α(p_s) p - p`, `ṗ_s = p - p_s` (the well-mixed actSIS model);
* the threshold is `β̄* = 5/2`;
* the quadratic coefficient is `K₁ = 3/5 - 2/5 = 1/5 > 0` for the null vectors `v = w = (1)`, so
  the branch is subcritical; the printed coefficient with a factor `2` on the second term would
  be `3/5 - 4/5 = -1/5`.
-/

open Set Matrix

namespace DomainsTest.Biology.Epidemiology.ActiveControlNetworkSIS

open Domains.Biology.Epidemiology.ActiveControlNetworkSIS

/-- One population with `A = Â = (1)`, `δ = 1`, `τ_s = 1` and `α(p) = 2/5 + (3/5) p`. -/
noncomputable def P1 : Params 1 where
  A := !![1]
  Ahat := !![1]
  δ := fun _ => 1
  α := fun _ x => 2 / 5 + 3 / 5 * x
  τ := 1
  isSymm_A := by ext i j; simp
  zero_or_one_A := fun j k => by simp
  zero_or_one_Ahat := fun j k => by simp
  inDegree_pos := fun j => by simp
  δ_pos := fun j => one_pos
  τ_pos := one_pos
  contDiff_α := fun j => by fun_prop
  α_mem := fun j x hx => by
    obtain ⟨h0, h1⟩ := hx
    exact ⟨by linarith, by linarith⟩
  α_zero_ne := fun j => by norm_num

/-- The vector field is the well-mixed actSIS model. -/
example (β : ℝ) (p ps : ℝ) :
    P1.field β (fun _ => p, fun _ => ps) =
      (fun _ => (1 - p) * β * (2 / 5 + 3 / 5 * ps) * p - p, fun _ => -ps + p) := by
  ext j <;> simp [Params.field, Params.perceived, P1]

example (β : ℝ) : P1.field β 0 = 0 := P1.field_zero β

example : deriv (P1.α 0) 0 = 3 / 5 := by
  simp [P1]

/-- The quadratic coefficient is `3/5 - 2/5 = 1/5`. -/
example : P1.K₁ (fun _ => 1) (fun _ => 1) = 1 / 5 := by
  have hd : deriv (fun x : ℝ => 2 / 5 + 3 / 5 * x) 0 = 3 / 5 := by simp
  simp [Params.K₁, Params.perceived, P1, hd]
  norm_num

/-- The threshold of the one-population example is `β̄* = 5/2`. -/
example : P1.betaStar = 5 / 2 := by
  have hM : (P1.contactMatrix * Matrix.diagonal (fun j => (P1.δ j)⁻¹)).map (algebraMap ℝ ℂ) =
      algebraMap ℂ (Matrix (Fin 1) (Fin 1) ℂ) (2 / 5) := by
    ext i j
    fin_cases i
    fin_cases j
    simp [Params.contactMatrix, P1, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.algebraMap_eq_diagonal]
  have hr : Params.specRadius (P1.contactMatrix * Matrix.diagonal (fun j => (P1.δ j)⁻¹)) =
      2 / 5 := by
    unfold Params.specRadius
    rw [hM]
    have hs : spectrum ℂ (algebraMap ℂ (Matrix (Fin 1) (Fin 1) ℂ) (2 / 5)) = {(2 / 5 : ℂ)} :=
      spectrum.scalar_eq (2 / 5)
    unfold spectralRadius
    rw [quasispectrum_eq_spectrum_union_zero, hs]
    simp only [iSup_singleton, Set.singleton_union, iSup_insert]
    simp only [nnNorm_zero, ENNReal.coe_zero, zero_le, max_eq_left, ENNReal.coe_toReal, coe_nnNorm]
    simp
  rw [Params.betaStar, hr]
  norm_num

end DomainsTest.Biology.Epidemiology.ActiveControlNetworkSIS
