/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.StochasticPatchModel
import Mathlib.Probability.Independence.InfinitePi

/-!
# Tests for the stochastic patch model definitions

Witnesses for the declarations of `Domains.Biology.Ecology.StochasticPatchModel`:

* the Beverton–Holt response `2 / (1 + x)` has the fixed point `1` in a single patch;
* the dispersal matrix `(1 - η) I + η U_2` has the column sums `1` and, for `η = 1`, is primitive;
* the coordinates of the product measure of Dirac masses at the constant environment with `r = 2`,
  `κ = 1` and all the dispersal weights `1 / 2` form an i.i.d. sequence satisfying Assumption 2.3
  for two patches, and its metapopulation growth rate is `ln 2`.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open Domains.Biology.Ecology.StochasticPatchModel

namespace DomainsTest.Biology.Ecology.StochasticPatchModel

/-- In a single patch with no dispersal loss the Beverton–Holt response `2 / (1 + x)` has the
fixed point `1`. -/
example : patchStep (n := 1) (Matrix.of fun _ _ => (1 : ℝ)) (fun _ => bhGrowth 2 1)
    (fun _ => 1) = fun _ => 1 := by
  ext i
  simp [patchStep, bhGrowth]
  norm_num

/-- The columns of the dispersal matrix `(1 - η) I + η U_2` sum to `1`. -/
example (η : ℝ) (j : Fin 2) : ∑ i, uniformDispersal 2 η i j = 1 := by
  fin_cases j <;> simp [uniformDispersal, Fin.sum_univ_two] <;> ring

/-- Complete mixing is primitive. -/
example : (uniformDispersal 2 1).IsPrimitive := by
  refine ⟨fun i j => ?_, 1, one_pos, fun i j => ?_⟩ <;> simp [uniformDispersal]

/-- The constant environment: `r = 2`, `κ = 1`, all the dispersal weights `1 / 2`. -/
noncomputable def env : PatchEnv 2 := (fun _ => 2, fun _ => 1, fun _ _ => 1 / 2)

/-- The coordinates of the product of Dirac masses form an i.i.d. sequence. -/
example : IsIID (Measure.infinitePi fun _ : ℕ => Measure.dirac env)
    (fun (t : ℕ) (ω : ℕ → PatchEnv 2) => ω t) := by
  refine ⟨fun t => measurable_pi_apply t, ?_, fun t => ?_⟩
  · exact iIndepFun_infinitePi (P := fun _ : ℕ => Measure.dirac env) (X := fun _ => id)
      (fun _ => measurable_id)
  · refine ⟨(measurable_pi_apply t).aemeasurable, (measurable_pi_apply 0).aemeasurable, ?_⟩
    rw [Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]

/-- The constant environment satisfies Assumption 2.3 for two patches (the constant sequence
`r = 2`, `κ = 1`, `d = 1 / 2`). -/
example : IsBHEnvironment (n := 2) (Measure.infinitePi fun _ : ℕ => Measure.dirac env)
    (fun (t : ℕ) (ω : ℕ → PatchEnv 2) => ω t) where
  iid := by
    refine ⟨fun t => measurable_pi_apply t, ?_, fun t => ?_⟩
    · exact iIndepFun_infinitePi (P := fun _ : ℕ => Measure.dirac env) (X := fun _ => id)
        (fun _ => measurable_id)
    · refine ⟨(measurable_pi_apply t).aemeasurable, (measurable_pi_apply 0).aemeasurable, ?_⟩
      rw [Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]
  moment := by
    rw [Measure.infinitePi_dirac]
    exact integrable_dirac eNorm_lt_top
  ae := by
    rw [Measure.infinitePi_dirac, ae_dirac_eq]
    simp [env]
    norm_num

/-- The metapopulation growth rate of the constant environment is `ln 2`: the matrix
`D Λ(0) = [[1, 1], [1, 1]]` doubles the total size at each step. -/
example (Ñ₀ : Fin 2 → ℝ) (h0 : 0 < ∑ i, Ñ₀ i) :
    HasGrowthRate bhFitness dispersal (Measure.infinitePi fun _ : ℕ => Measure.dirac env)
      (fun (t : ℕ) (ω : ℕ → PatchEnv 2) => ω t) Ñ₀ (Real.log 2 : ℝ) := by
  unfold HasGrowthRate
  rw [Measure.infinitePi_dirac, ae_dirac_eq]
  show Tendsto _ atTop _
  have hsum : ∀ t : ℕ, ∑ i, linTraj bhFitness dispersal
      (fun (t : ℕ) (ω : ℕ → PatchEnv 2) => ω t) Ñ₀ (fun _ => env) t i = 2 ^ t * ∑ i, Ñ₀ i := by
    intro t
    induction t with
    | zero => simp [linTraj]
    | succ t ih =>
      have h1 : ∀ i, linTraj bhFitness dispersal (fun (t : ℕ) (ω : ℕ → PatchEnv 2) => ω t)
          Ñ₀ (fun _ => env) (t + 1) i =
          linTraj bhFitness dispersal (fun (t : ℕ) (ω : ℕ → PatchEnv 2) => ω t) Ñ₀
            (fun _ => env) t 0 +
          linTraj bhFitness dispersal (fun (t : ℕ) (ω : ℕ → PatchEnv 2) => ω t) Ñ₀
            (fun _ => env) t 1 := by
        intro i
        simp [linTraj, linStep, Fin.sum_univ_two, dispersal, bhFitness, bhGrowth, env]
      simp only [h1, Fin.sum_univ_two] at ih ⊢
      rw [pow_succ]
      linarith
  have hlim : Tendsto (fun t : ℕ => (t : ℝ)⁻¹ * Real.log (2 ^ t * ∑ i, Ñ₀ i)) atTop
      (nhds (Real.log 2)) := by
    have hev : ∀ᶠ t : ℕ in atTop, Real.log 2 + Real.log (∑ i, Ñ₀ i) * (t : ℝ)⁻¹ =
        (t : ℝ)⁻¹ * Real.log (2 ^ t * ∑ i, Ñ₀ i) := by
      filter_upwards [eventually_gt_atTop 0] with t ht
      have htpos : (0 : ℝ) < t := by exact_mod_cast ht
      rw [Real.log_mul (by positivity) h0.ne', Real.log_pow]
      field_simp
    have h2 : Tendsto (fun t : ℕ => Real.log 2 + Real.log (∑ i, Ñ₀ i) * (t : ℝ)⁻¹) atTop
        (nhds (Real.log 2)) := by
      have h3 : Tendsto (fun t : ℕ => (t : ℝ)⁻¹) atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      simpa using (tendsto_const_nhds (x := Real.log 2)).add
        ((tendsto_const_nhds (x := Real.log (∑ i, Ñ₀ i))).mul h3)
    exact h2.congr' hev
  simp only [hsum]
  exact EReal.tendsto_coe.mpr hlim

end DomainsTest.Biology.Ecology.StochasticPatchModel
