/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.CommutingMetapopulationSIR
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Tests for the day–night commuting metapopulation SIR model

Two cities, a capital `0` whose residents stay at home and a satellite `1` half of whose residents
spend the day in the capital: populations `n = (1, 1)`, commuting matrix
`P = [[1, 0], [1/2, 1/2]]`, infection rates `β = (2, 1)`, recovery rate `γ = 1` and `μ = 0`. These
parameters are admissible and city `0` is a capital in the sense of the metropolitan hypothesis:
non-vacuity witnesses for `Parameters.IsAdmissible` and for that hypothesis. At `α = 1/2` the vector
field at the state `S = (1/2, 1)`, `I = (1/2, 0)`, `R = (0, 0)` is computed by hand, with the
effective daytime prevalences `I^eff = (1/3, 0)`. The disease-free state
lies in `C` and solves the switched model for all parameters, switching times and values of the
switch, and for `μ = 1` and every real `r` the infection-free curve `S_i = 1 - r e^{-t}`, `I_i = 0`,
`R_i = r e^{-t}` is a solution, which for `r = 1/2` starts in `C` and is not constant. For the two
cities and `α = 1/2`, `reproduction_number_bounds` gives the row sums `2` and `5/4` of `F V⁻¹` and
the bounds `5/4 ≤ R₀ ≤ 11/6`, the lower one from Theorem 2.1 and the upper one from Theorem 2.2.
-/

open Matrix Set Finset

namespace DomainsTest.Biology.Epidemiology.CommutingMetapopulationSIR

open Domains.Biology.Epidemiology.CommutingMetapopulationSIR
open MathlibExt.Biology.Epidemiology

/-- Two cities: a capital `0` whose residents stay at home and a satellite `1` half of whose
residents spend the day in the capital, with populations `(1, 1)`, infection rates `(2, 1)`,
recovery rate `1` and no births or deaths. -/
noncomputable def twoCities : Parameters (Fin 2) where
  n := ![1, 1]
  P := !![1, 0; 1 / 2, 1 / 2]
  β := ![2, 1]
  γ := 1
  μ := 0

/-- Non-vacuity of `Parameters.IsAdmissible`: the two cities satisfy it. -/
theorem twoCities_isAdmissible : twoCities.IsAdmissible where
  n_pos i := by fin_cases i <;> norm_num [twoCities]
  P_nonneg i j := by fin_cases i <;> fin_cases j <;> norm_num [twoCities]
  P_rowSum i := by fin_cases i <;> norm_num [twoCities, Fin.sum_univ_two]
  β_nonneg i := by fin_cases i <;> norm_num [twoCities]
  γ_nonneg := by norm_num [twoCities]
  μ_nonneg := by norm_num [twoCities]
  γ_add_μ_pos := by norm_num [twoCities]

/-- Non-vacuity of the metropolitan hypothesis: city `0` is a capital of the two cities, whose
residents stay at home, while those of city `1` work at home or in the capital. -/
theorem twoCities_isMetropolitan : IsMetropolitan twoCities 0 := by
  refine ⟨fun j hj => ?_, fun i hi j hjc hji => ?_⟩
  · fin_cases j <;> simp_all [twoCities]
  · fin_cases i <;> fin_cases j <;> simp_all

/-- For the two cities and the switch at `1/2`, at the state `S = (1/2, 1)`, `I = (1/2, 0)`,
`R = (0, 0)`, the effective daytime populations are `(3/2, 1/2)`, the effective daytime prevalences
`(1/3, 0)`, and the vector field is `((-5/12, -1/12, 1/2), (-1/6, 1/6, 0))`. -/
example : (∀ j, effectivePopulation twoCities j = ![3 / 2, 1 / 2] j) ∧
    (∀ j, effectivePrevalence twoCities ![1 / 2, 0] j = ![1 / 3, 0] j) ∧
    field twoCities (1 / 2) ![![1 / 2, 1 / 2, 0], ![1, 0, 0]] =
      ![![-5 / 12, -1 / 12, 1 / 2], ![-1 / 6, 1 / 6, 0]] := by
  refine ⟨fun j => ?_, fun j => ?_, ?_⟩
  · fin_cases j <;> norm_num [effectivePopulation, twoCities, Fin.sum_univ_two]
  · fin_cases j <;> norm_num [effectivePrevalence, effectivePopulation, twoCities, Fin.sum_univ_two]
  · ext i c
    fin_cases i <;> fin_cases c <;>
      norm_num [field, dayForce, effectivePrevalence, effectivePopulation, twoCities,
        Fin.sum_univ_two]

/-- The disease-free state `S_i = 1`, `I_i = R_i = 0` lies in `C`, for every finite set of
cities. -/
theorem dfe_mem_simplex {ι : Type*} [Fintype ι] : (dfe : ι → Fin 3 → ℝ) ∈ simplex ι := by
  intro i
  refine ⟨fun c => ?_, by simp [dfe]⟩
  fin_cases c <;> simp [dfe]

/-- The disease-free state is a solution of the switched model, for all parameters on a finite set
of cities, switching times and values of the switch. -/
theorem dfe_isSwitchedSolution {ι : Type*} [Fintype ι] (p : Parameters ι) (t a : ℕ → ℝ) :
    IsSwitchedSolution p t a fun _ => dfe := by
  intro k s _
  dsimp only
  rw [field_dfe]
  exact hasDerivWithinAt_const _ _ _

/-- For parameters on a finite set of cities with `μ = 1` and every real `r`, the infection-free
curve `S_i = 1 - r e^{-t}`, `I_i = 0`, `R_i = r e^{-t}` is a solution of the switched model, for all
switching times and values of the switch. -/
theorem infectionFree_isSwitchedSolution {ι : Type*} [Fintype ι] (p : Parameters ι)
    (hμ : p.μ = 1) (r : ℝ) (t a : ℕ → ℝ) :
    IsSwitchedSolution p t a fun s _ => ![1 - r * Real.exp (-s), 0, r * Real.exp (-s)] := by
  intro k s _
  dsimp only
  have he : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-s)) s := by
    have := (Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)
    simpa [Function.comp_def] using this
  refine HasDerivAt.hasDerivWithinAt ?_
  refine hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun c => ?_
  fin_cases c
  · have hv : field p (a k) (fun _ => ![1 - r * Real.exp (-s), 0, r * Real.exp (-s)]) i 0 =
        r * Real.exp (-s) := by
      simp [field, hμ, dayForce, effectivePrevalence]
    simp only [Fin.zero_eta, Matrix.cons_val_zero]
    rw [hv]
    convert (he.const_mul r).const_sub 1 using 1
    ring
  · have hv : field p (a k) (fun _ => ![1 - r * Real.exp (-s), 0, r * Real.exp (-s)]) i 1 = 0 := by
      simp [field, hμ, dayForce, effectivePrevalence]
    simp only [Fin.mk_one, Matrix.cons_val_one]
    rw [hv]
    exact hasDerivAt_const s (0 : ℝ)
  · have hv : field p (a k) (fun _ => ![1 - r * Real.exp (-s), 0, r * Real.exp (-s)]) i 2 =
        -(r * Real.exp (-s)) := by
      simp [field, hμ, dayForce, effectivePrevalence]
    simp only [Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    rw [hv]
    convert he.const_mul r using 1
    ring

/-- The infection-free curve with `r = 1/2` starts in `C` and is not constant. -/
example :
    (fun _ : Fin 2 => ![1 - 1 / 2 * Real.exp (-0), 0, 1 / 2 * Real.exp (-0)]) ∈ simplex (Fin 2) ∧
    (fun _ : Fin 2 => ![1 - 1 / 2 * Real.exp (-1), 0, 1 / 2 * Real.exp (-1)]) ≠
      fun _ : Fin 2 => ![1 - 1 / 2 * Real.exp (-0), 0, 1 / 2 * Real.exp (-0)] := by
  refine ⟨fun i => ⟨fun c => ?_, by norm_num⟩, fun h => ?_⟩
  · fin_cases c <;> norm_num
  · have h2 := congrFun (congrFun h 0) 2
    simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, neg_zero, Real.exp_zero,
      mul_one] at h2
    have : Real.exp (-1) < 1 := by
      rw [Real.exp_lt_one_iff]
      norm_num
    linarith

/-- For the two cities and `α = 1/2`, the row sums of `F V⁻¹` are `2` and `5/4`. -/
example : (∑ l, (newInfectionMatrix twoCities (1 / 2) * (transferMatrix twoCities)⁻¹) 0 l = 2) ∧
    ∑ l, (newInfectionMatrix twoCities (1 / 2) * (transferMatrix twoCities)⁻¹) 1 l = 5 / 4 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hrow, -⟩ :=
    reproduction_number_bounds twoCities_isAdmissible (α := 1 / 2) ⟨by norm_num, by norm_num⟩
  rw [hrow, hrow]
  norm_num [isolatedR0, twoCities, Fin.sum_univ_two]

/-- For the two cities and `α = 1/2`, Theorem 2.1 gives `R₀ ≥ 5/4` and Theorem 2.2, with the
capital `0`, gives `R₀ ≤ 11/6`. -/
example : 5 / 4 ≤ NextGenerationMatrix.R0 (newInfectionMatrix twoCities (1 / 2))
      (transferMatrix twoCities) ∧
    NextGenerationMatrix.R0 (newInfectionMatrix twoCities (1 / 2)) (transferMatrix twoCities) ≤
      11 / 6 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hlo, -, -, -, hmetro⟩ :=
    reproduction_number_bounds twoCities_isAdmissible (α := 1 / 2) ⟨by norm_num, by norm_num⟩
  obtain ⟨-, -, hup⟩ := hmetro 0 twoCities_isMetropolitan
  refine ⟨le_trans (Finset.le_inf' _ _ fun i _ => ?_) hlo, hup.trans ?_⟩
  · fin_cases i <;> norm_num [isolatedR0, twoCities, Fin.sum_univ_two]
  · have hξ : univ.sup' univ_nonempty (metropolitanDiagonal twoCities (1 / 2) 0) ≤ 1 :=
      Finset.sup'_le _ _ fun i _ => by
        fin_cases i <;> norm_num [metropolitanDiagonal, twoCities]
    have hP : effectivePopulation twoCities 0 = 3 / 2 := by
      norm_num [effectivePopulation, twoCities, Fin.sum_univ_two]
    have hs : ∑ i, twoCities.n i * twoCities.P i 0 ^ 2 = 5 / 4 := by
      norm_num [twoCities, Fin.sum_univ_two]
    rw [hP, hs]
    have hβ : twoCities.β 0 = 2 := rfl
    have hγ : twoCities.γ = 1 := rfl
    have hμ : twoCities.μ = 0 := rfl
    rw [hβ, hγ, hμ]
    linarith

end DomainsTest.Biology.Epidemiology.CommutingMetapopulationSIR
