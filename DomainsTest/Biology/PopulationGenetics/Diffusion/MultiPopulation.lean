/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.PopulationGenetics.Diffusion.MultiPopulation
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Tests for the multi-population diffusion

* The forward operator on a two-population example with asymmetric migration, and with the two
  migration rates swapped, which pins the convention `M i j = M_{i←j}` (migration into
  population `i` from population `j`).
* Non-vacuity of `SolvesDiffusionEquation`: the stationary Poisson-random-field density for one
  population (`stationary_iff_eq_prfDensity`), which is not identically zero, and the stationary
  density `1 / (x_0 x_1)` of two isolated neutral populations.
* The parameter of the one-population stationary solution is `σ = ν γ`, not `γ`: for `ν = 2` and
  `γ = 1` the Sawyer–Hartl density with `σ = 1` does not solve the equation.
* Demographic events: the admixture of a point mass, the removal of a population from the
  uniform density on the cube and from the density `x_0 + x_1`, and admixture keeping a measure
  on the unit cube.
-/

namespace DomainsTest.Biology.PopulationGenetics.Diffusion.MultiPopulation

open MeasureTheory Set Filter Real Polynomial
open scoped Topology ENNReal
open MathlibExt.Biology.PopulationGenetics.Diffusion
open Domains.Biology.PopulationGenetics.Diffusion.MultiPopulation

-- Second derivatives of polynomial functions.
private theorem deriv_deriv_eval (p : ℝ[X]) (x : ℝ) :
    deriv (deriv fun s => p.eval s) x = (derivative (derivative p)).eval x := by
  have : (deriv fun s => p.eval s) = fun s => (derivative p).eval s := by
    funext s
    exact Polynomial.deriv p
  rw [this, Polynomial.deriv]

/-- **Migration convention.** For two populations with `ν = (1, 2)`, no selection, migration
`M_{0←1} = 3` and `M_{1←0} = 5`, and the density `φ(x) = x_0`, the forward operator at
`x = (1/2, 1/4)` is `4`: the drift terms are `(1 - 3 x_0) / ν_0 = -1/2` and `-x_0 / ν_1 = -1/4`,
and the migration terms `-M_{0←1} (x_1 - 2 x_0) = 9/4` and `M_{1←0} x_0 = 5/2`. -/
example : forwardOperator ![1, 2] ![0, 0] ![![0, 3], ![5, 0]] (fun y => y 0)
    ![1 / 2, 1 / 4] = 4 := by
  rw [forwardOperator_eq_deriv_update]
  simp only [Fin.sum_univ_two]
  have e00 : (fun s : ℝ => s * (1 - s) / (![1, 2] : Fin 2 → ℝ) 0 *
      Function.update (![1 / 2, 1 / 4] : Fin 2 → ℝ) 0 s 0) =
        fun s => (X ^ 2 - X ^ 3 : ℝ[X]).eval s := by
    funext s
    simp
    ring
  have e01 : (fun s : ℝ => s * (1 - s) / (![1, 2] : Fin 2 → ℝ) 1 *
      Function.update (![1 / 2, 1 / 4] : Fin 2 → ℝ) 1 s 0) =
        fun s => (C (1 / 4) * (X - X ^ 2) : ℝ[X]).eval s := by
    funext s
    simp
    ring
  have e10 : (fun s : ℝ => ((![0, 0] : Fin 2 → ℝ) 0 * s * (1 - s) +
      ((![![0, 3], ![5, 0]] : Fin 2 → Fin 2 → ℝ) 0 0 *
        (Function.update (![1 / 2, 1 / 4] : Fin 2 → ℝ) 0 s 0 - s) +
        (![![0, 3], ![5, 0]] : Fin 2 → Fin 2 → ℝ) 0 1 *
        (Function.update (![1 / 2, 1 / 4] : Fin 2 → ℝ) 0 s 1 - s))) *
      Function.update (![1 / 2, 1 / 4] : Fin 2 → ℝ) 0 s 0) =
        fun s => (C 3 * (C (1 / 4) - X) * X : ℝ[X]).eval s := by
    funext s
    simp
  have e11 : (fun s : ℝ => ((![0, 0] : Fin 2 → ℝ) 1 * s * (1 - s) +
      ((![![0, 3], ![5, 0]] : Fin 2 → Fin 2 → ℝ) 1 0 *
        (Function.update (![1 / 2, 1 / 4] : Fin 2 → ℝ) 1 s 0 - s) +
        (![![0, 3], ![5, 0]] : Fin 2 → Fin 2 → ℝ) 1 1 *
        (Function.update (![1 / 2, 1 / 4] : Fin 2 → ℝ) 1 s 1 - s))) *
      Function.update (![1 / 2, 1 / 4] : Fin 2 → ℝ) 1 s 0) =
        fun s => (C 5 * (C (1 / 2) - X) * C (1 / 2) : ℝ[X]).eval s := by
    funext s
    simp
  rw [e00, e01, deriv_deriv_eval, deriv_deriv_eval, e10, e11, Polynomial.deriv,
    Polynomial.deriv]
  simp
  norm_num

/-- **Migration convention, rates swapped.** With `M_{0←1} = 5` and `M_{1←0} = 3` instead, and
everything else as above, the forward operator is `9/2`: the migration terms are now
`-M_{0←1} (x_1 - 2 x_0) = 15/4` and `M_{1←0} x_0 = 3/2`. -/
example : forwardOperator ![1, 2] ![0, 0] ![![0, 5], ![3, 0]] (fun y => y 0)
    ![1 / 2, 1 / 4] = 9 / 2 := by
  rw [forwardOperator_eq_deriv_update]
  simp only [Fin.sum_univ_two]
  have e00 : (fun s : ℝ => s * (1 - s) / (![1, 2] : Fin 2 → ℝ) 0 *
      Function.update (![1 / 2, 1 / 4] : Fin 2 → ℝ) 0 s 0) =
        fun s => (X ^ 2 - X ^ 3 : ℝ[X]).eval s := by
    funext s
    simp
    ring
  have e01 : (fun s : ℝ => s * (1 - s) / (![1, 2] : Fin 2 → ℝ) 1 *
      Function.update (![1 / 2, 1 / 4] : Fin 2 → ℝ) 1 s 0) =
        fun s => (C (1 / 4) * (X - X ^ 2) : ℝ[X]).eval s := by
    funext s
    simp
    ring
  have e10 : (fun s : ℝ => ((![0, 0] : Fin 2 → ℝ) 0 * s * (1 - s) +
      ((![![0, 5], ![3, 0]] : Fin 2 → Fin 2 → ℝ) 0 0 *
        (Function.update (![1 / 2, 1 / 4] : Fin 2 → ℝ) 0 s 0 - s) +
        (![![0, 5], ![3, 0]] : Fin 2 → Fin 2 → ℝ) 0 1 *
        (Function.update (![1 / 2, 1 / 4] : Fin 2 → ℝ) 0 s 1 - s))) *
      Function.update (![1 / 2, 1 / 4] : Fin 2 → ℝ) 0 s 0) =
        fun s => (C 5 * (C (1 / 4) - X) * X : ℝ[X]).eval s := by
    funext s
    simp
  have e11 : (fun s : ℝ => ((![0, 0] : Fin 2 → ℝ) 1 * s * (1 - s) +
      ((![![0, 5], ![3, 0]] : Fin 2 → Fin 2 → ℝ) 1 0 *
        (Function.update (![1 / 2, 1 / 4] : Fin 2 → ℝ) 1 s 0 - s) +
        (![![0, 5], ![3, 0]] : Fin 2 → Fin 2 → ℝ) 1 1 *
        (Function.update (![1 / 2, 1 / 4] : Fin 2 → ℝ) 1 s 1 - s))) *
      Function.update (![1 / 2, 1 / 4] : Fin 2 → ℝ) 1 s 0) =
        fun s => (C 3 * (C (1 / 2) - X) * C (1 / 2) : ℝ[X]).eval s := by
    funext s
    simp
  rw [e00, e01, deriv_deriv_eval, deriv_deriv_eval, e10, e11, Polynomial.deriv,
    Polynomial.deriv]
  simp
  norm_num

/-- **Non-vacuity, one population.** With `ν = 2`, `γ = 0` and no migration, the neutral
Sawyer–Hartl density with `θ = 1` (`1 / x` on `(0, 1)`, `prfDensity_zero`), constant in time,
solves the diffusion equation at all times. -/
example : SolvesDiffusionEquation (fun _ => ![2]) (fun _ => ![0]) (fun _ => 0) univ
    (fun _ y => prfDensity 1 0 (y 0)) := by
  have h := (stationary_iff_eq_prfDensity (ν := ![2]) (γ := ![0]) (by norm_num) 0
    univ_nonempty 1 (fun y => prfDensity 1 0 (y 0))).2 (fun x _ => by simp)
  simpa using h.1

/-- The solution above is not zero: it is `2` at the frequency `1/2`. -/
example : prfDensity 1 0 ((fun _ : Fin 1 => (1 / 2 : ℝ)) 0) = 2 := by
  rw [prfDensity_zero 1 (by norm_num)]
  norm_num

/-- **Non-vacuity, two populations.** For two isolated neutral populations (`γ = 0`, `M = 0`)
of any relative sizes `ν`, the density `1 / (x_0 x_1)`, constant in time, solves the diffusion
equation at all times: each drift term `½ ∂²/∂x_i² [x_i (1 - x_i) / ν_i · φ]` is the second
derivative of a function affine in `x_i`. -/
example (ν : Fin 2 → ℝ) :
    SolvesDiffusionEquation (fun _ => ν) (fun _ => 0) (fun _ => 0) univ
      (fun _ y => 1 / (y 0 * y 1)) := by
  rw [solvesDiffusionEquation_const_iff univ_nonempty]
  refine ⟨?_, fun x hx => ?_⟩
  · refine ContDiffOn.div contDiffOn_const (by fun_prop) fun y hy => ?_
    exact mul_ne_zero (mem_univ_pi.1 hy 0).1.ne' (mem_univ_pi.1 hy 1).1.ne'
  · have hx0 := (mem_univ_pi.1 hx 0).1
    have hx1 := (mem_univ_pi.1 hx 1).1
    rw [forwardOperator_eq_deriv_update]
    simp only [Fin.sum_univ_two, Pi.zero_apply, zero_mul, zero_add, Finset.sum_const_zero]
    have h0 : (fun s : ℝ => s * (1 - s) / ν 0 * (1 / (Function.update x 0 s 0 *
        Function.update x 0 s 1))) =ᶠ[𝓝 (x 0)]
          fun s => (C (1 / (ν 0 * x 1)) * (1 - X) : ℝ[X]).eval s := by
      filter_upwards [lt_mem_nhds hx0] with s hs
      simp
      field_simp
    have h1 : (fun s : ℝ => s * (1 - s) / ν 1 * (1 / (Function.update x 1 s 0 *
        Function.update x 1 s 1))) =ᶠ[𝓝 (x 1)]
          fun s => (C (1 / (ν 1 * x 0)) * (1 - X) : ℝ[X]).eval s := by
      filter_upwards [lt_mem_nhds hx1] with s hs
      simp
      field_simp
    rw [h0.deriv.deriv_eq, h1.deriv.deriv_eq, deriv_deriv_eval, deriv_deriv_eval]
    simp

/-- **The stationary solution has `σ = ν γ`.** For one population with `ν = 2` and `γ = 1`, the
Sawyer–Hartl density with `θ = 1` and `σ = γ = 1`, constant in time, does not solve the
diffusion equation: by `stationary_iff_eq_prfDensity` it would equal the density with
`σ = ν γ = 2` on `(0, 1)`, and the two differ at `1/2`. -/
example : ¬ SolvesDiffusionEquation (fun _ => ![2]) (fun _ => ![1]) (fun _ => 0) univ
    (fun _ y => prfDensity 1 1 (y 0)) := by
  intro h
  have key := (stationary_iff_eq_prfDensity (ν := ![2]) (γ := ![1]) (by norm_num) 0
    univ_nonempty 1 (fun y => prfDensity 1 1 (y 0))).1
    ⟨h, tendsto_weighted_prfDensity_zero 1 1, tendsto_weighted_prfDensity_one 1 1⟩
    (fun _ => 1 / 2) (mem_univ_pi.2 fun _ => by norm_num)
  norm_num at key
  rw [prfDensity_of_ne_zero 1 one_ne_zero, prfDensity_of_ne_zero 1 two_ne_zero] at key
  have e2 : exp (-2) = exp (-1) ^ 2 := by
    rw [← exp_nat_mul]
    norm_num
  have e4 : exp (-4) = exp (-1) ^ 4 := by
    rw [← exp_nat_mul]
    norm_num
  norm_num [e2, e4] at key
  have ha0 : 0 < exp (-1 : ℝ) := exp_pos _
  have ha1 : exp (-1 : ℝ) < 1 := exp_lt_one_iff.2 (by norm_num)
  have h1 : (1 : ℝ) - exp (-1) ^ 2 ≠ 0 := by nlinarith
  have h2 : (1 : ℝ) - exp (-1) ^ 4 ≠ 0 := by
    nlinarith [pow_pos ha0 2, pow_lt_one₀ ha0.le ha1 (n := 4) (by norm_num)]
  field_simp at key
  have hz : exp (-1) * (1 - exp (-1)) ^ 3 * (1 + exp (-1)) = 0 := by
    linear_combination (-1) * key
  have hp : 0 < exp (-1) * (1 - exp (-1)) ^ 3 * (1 + exp (-1)) := by
    have : 0 < 1 - exp (-1) := sub_pos.2 ha1
    positivity
  linarith

/-- **Admixture of a point mass.** Sites all at the frequencies `(1/2, 1/4)` in two populations,
admixed into a third population with `f = 1/3`, are all at `(1/2, 1/4, 1/3)`, since
`1/3 · 1/2 + 2/3 · 1/4 = 1/3`. -/
example : admix 0 1 (1 / 3) (Measure.dirac (![1 / 2, 1 / 4] : Fin 2 → ℝ)) =
    Measure.dirac (![1 / 2, 1 / 4, 1 / 3] : Fin 3 → ℝ) := by
  rw [admix, Measure.map_dirac]
  congr 1
  funext k
  fin_cases k <;> simp [Fin.snoc]
  norm_num

/-- **Removal from the uniform density.** Removing any of three populations from the uniform
density on `[0, 1]^3` gives the uniform density on `[0, 1]^2`. -/
example (k : Fin 3) :
    removePopulation k ((volume.restrict (Icc (0 : Fin 3 → ℝ) 1)).withDensity fun _ => 1) =
      volume.restrict (Icc (0 : Fin 2 → ℝ) 1) := by
  rw [removePopulation_restrict_withDensity k measurable_const]
  simp

/-- **Removal integrates over the removed frequency.** Removing the second of two populations
from the density `x_0 + x_1` on `[0, 1]^2` gives the density `∫_0^1 (x_0 + t) dt = x_0 + 1/2`
on `[0, 1]`. -/
example : removePopulation 1 ((volume.restrict (Icc (0 : Fin 2 → ℝ) 1)).withDensity
      fun x => ENNReal.ofReal (x 0 + x 1)) =
    (volume.restrict (Icc (0 : Fin 1 → ℝ) 1)).withDensity
      fun y => ENNReal.ofReal (y 0 + 1 / 2) := by
  rw [removePopulation_restrict_withDensity 1 (by fun_prop)]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
  have hy0 : 0 ≤ y 0 := hy.1 0
  have e : ∀ t : ℝ, (Fin.insertNth (1 : Fin 2) t y : Fin 2 → ℝ) 0 +
      (Fin.insertNth (1 : Fin 2) t y : Fin 2 → ℝ) 1 = y 0 + t := fun t => rfl
  simp only [e]
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · congr 1
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_add intervalIntegrable_const
        intervalIntegral.intervalIntegrable_id]
    simp
  · exact (continuous_const.add continuous_id).integrableOn_Icc
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    simp only [Pi.zero_apply]
    linarith [ht.1]

/-- **Admixture stays in the cube.** Admixing a third population with `f = 1/2` into the
uniform density on `[0, 1]^2` gives a measure carried by `[0, 1]^3`. -/
example : admix 0 1 (1 / 2) (volume.restrict (Icc (0 : Fin 2 → ℝ) 1)) (Icc 0 1)ᶜ = 0 := by
  refine admix_compl_Icc ⟨by norm_num, by norm_num⟩ ?_
  rw [Measure.restrict_apply measurableSet_Icc.compl]
  simp

end DomainsTest.Biology.PopulationGenetics.Diffusion.MultiPopulation
