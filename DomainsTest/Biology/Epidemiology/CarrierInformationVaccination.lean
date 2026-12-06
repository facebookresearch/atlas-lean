/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.CarrierInformationVaccination
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Tests for the carrier model with information-dependent vaccination

The baseline parameters of the source's Table 1 (`table1`, with the information delay `T = 10`
days, so `a = 365.25 / 10` per year, and `k = h / Ñ` with `h = 1/2`) are admissible, a
non-vacuity witness for `Parameters.IsAdmissible`. With them: the vector field at a state, the
rate of change of the total population, the disease-free equilibrium `(10⁶/3, 2·10⁶/3, 0, 0, 0, 0)`
in `Ω`, a disease-free state with recovered individuals that is no equilibrium, the matrices `F`
and `V`, and `R₀ = 929500/826829 > 1` computed exactly, with the unstable mode of `F - V` that it
gives. The information index of a constant prevalence `c` is `k c`. The constant solution at the
disease-free equilibrium satisfies the hypotheses of the invariance and attraction statements, and
an explicit disease-free solution started at total population `2 Ñ` keeps `N > Ñ` at every time:
it approaches `Ω` without ever entering it.
-/

open Set Filter

namespace DomainsTest.Biology.Epidemiology.CarrierInformationVaccination

open Domains.Biology.Epidemiology.CarrierInformationVaccination
open MathlibExt.Biology.Epidemiology

/-! ### The baseline parameters -/

/-- The baseline values of the source's Table 1 (rates per year), with the information delay
`T = 10` days (`a = 365.25 / 10`) and `k = h / Ñ` for the information coverage `h = 1/2` and
`Ñ = Λ / μ = 10⁶`. -/
noncomputable def table1 : Parameters where
  Λ := 20000
  β := 100
  ε := 13 / 10
  μ := 1 / 50
  ν₀ := 1 / 25
  b := 2000
  σ := 26
  δ := 26
  ρ := 52
  d := 26 / 5
  φ := 1 / 10
  a := 1461 / 40
  k := 1 / 2000000

/-- The baseline parameters satisfy the standing hypotheses: a non-vacuity witness for
`Parameters.IsAdmissible`. -/
theorem table1_isAdmissible : table1.IsAdmissible where
  Λ_pos := by norm_num [table1]
  β_pos := by norm_num [table1]
  one_le_ε := by norm_num [table1]
  μ_pos := by norm_num [table1]
  ν₀_pos := by norm_num [table1]
  b_pos := by norm_num [table1]
  σ_pos := by norm_num [table1]
  δ_pos := by norm_num [table1]
  ρ_pos := by norm_num [table1]
  d_pos := by norm_num [table1]
  φ_pos := by norm_num [table1]
  a_pos := by norm_num [table1]
  k_pos := by norm_num [table1]

/-! ### The vector field and the disease-free equilibrium -/

/-- The vector field at the state `(S, V, C, I, R, M) = (500000, 400000, 50000, 25000, 25000, 0)`,
where `N = 10⁶` and `λ = 100 · (13/10 · 50000 + 25000) / 10⁶ = 9`. -/
example : field table1 ![500000, 400000, 50000, 25000, 25000, 0] =
    ![-4507500, 12000, 1899000, -130500, 2597000, 1461 / 3200] := by
  funext i
  fin_cases i <;> simp [field, forceOfInfection, totalPopulation, table1] <;> norm_num

/-- The total population changes at rate `N' = Λ - μ N - d I`. -/
example (x : Fin 6 → ℝ) :
    totalPopulation (field table1 x) = 20000 - totalPopulation x / 50 - 26 / 5 * x 3 := by
  rw [totalPopulation_field]
  simp only [table1]
  ring

/-- The disease-free equilibrium is `(10⁶/3, 2·10⁶/3, 0, 0, 0, 0)`. -/
theorem dfe_table1 : dfe table1 = ![1000000 / 3, 2000000 / 3, 0, 0, 0, 0] := by
  funext i
  fin_cases i <;> simp [dfe, table1] <;> norm_num

/-- The disease-free equilibrium is an equilibrium, by `reproduction_number`. -/
example : field table1 (dfe table1) = 0 :=
  (((reproduction_number table1 table1_isAdmissible).2.2.2.2.2.1 (dfe table1)).2 rfl).1

/-- A disease-free state with recovered individuals is no equilibrium: immunity wanes. -/
example : field table1 ![1000000 / 3, 2000000 / 3, 0, 0, 100, 0] ≠ 0 := by
  intro h
  have := congrFun h 4
  simp [field, table1] at this
  norm_num at this

/-- The disease-free equilibrium lies in the region `Ω`, whose bounds are `M ≤ 1/2` and
`10⁶/261 ≤ N ≤ 10⁶` here. -/
theorem dfe_mem_feasibleRegion : dfe table1 ∈ feasibleRegion table1 := by
  rw [dfe_table1]
  refine ⟨fun i => ?_, ?_, ?_, ?_⟩
  · fin_cases i <;> norm_num
  · simp [table1]
  · simp [totalPopulation, table1]
    norm_num
  · simp [totalPopulation, table1]
    norm_num

/-! ### The next-generation matrices and `R₀` -/

/-- `F = (β μ / (μ + ν₀)) [[ε, 1], [0, 0]]` with `β μ / (μ + ν₀) = 100/3`. -/
example : newInfectionMatrix table1 = !![130 / 3, 100 / 3; 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [newInfectionMatrix, table1] <;> norm_num

/-- `V = [[σ + δ + μ, 0], [-σ, ρ + μ + d]]`. -/
example : transferMatrix table1 = !![2601 / 50, 0; -26, 2861 / 50] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [transferMatrix, table1] <;> norm_num

/-- `R₀ = 929500/826829 ≈ 1.124` at the baseline. -/
theorem R0_table1 : R0 table1 = 929500 / 826829 := by
  simp only [R0, table1]
  norm_num

/-- The spectral radius of the next-generation matrix `F V⁻¹` is `929500/826829`, by
`reproduction_number`. -/
example : NextGenerationMatrix.R0 (newInfectionMatrix table1) (transferMatrix table1) =
    929500 / 826829 := by
  rw [(reproduction_number table1 table1_isAdmissible).2.2.2.2.2.2.2.2.2.2.2, R0_table1]

/-- Since `R₀ > 1` at the baseline, `F - V` has an eigenvalue with positive real part. -/
example : ∃ μ ∈ spectrum ℂ ((newInfectionMatrix table1 - transferMatrix table1).map
    (algebraMap ℝ ℂ)), 0 < μ.re := by
  refine (exists_re_pos_iff (by norm_num [table1]) (by norm_num [table1]) (by norm_num [table1])
    (by norm_num [table1]) (by norm_num [table1]) (by norm_num [table1])
    (by norm_num [table1])).2 ?_
  rw [R0_table1]
  norm_num

/-! ### The information index -/

/-- The information index of a constant prevalence `c` is `k c`, for `a > 0`: the memory kernel
has total weight `1`. -/
example {a k c : ℝ} (ha : 0 < a) (t : ℝ) : informationIndex a k (fun _ => c) t = k * c := by
  have e : (fun τ => k * c * (a * Real.exp (-(a * (t - τ))))) =
      fun τ => k * c * a * Real.exp (-(a * t)) * Real.exp (a * τ) := by
    funext τ
    rw [show -(a * (t - τ)) = -(a * t) + a * τ by ring, Real.exp_add]
    ring
  simp only [informationIndex, e, MeasureTheory.integral_const_mul, integral_exp_mul_Iic ha]
  have h1 : Real.exp (-(a * t)) * Real.exp (a * t) = 1 := by
    rw [← Real.exp_add]
    simp
  field_simp
  linear_combination (k * c) * h1

/-- The memory kernel with `a = 365.25 / 10` has total weight `1` and mean `40 / 1461` years
(ten days), by `reproduction_number`. -/
example : (∫ s in Ioi (0 : ℝ), table1.a * Real.exp (-(table1.a * s))) = 1 ∧
    ∫ s in Ioi (0 : ℝ), s * (table1.a * Real.exp (-(table1.a * s))) = 40 / 1461 := by
  obtain ⟨h1, h2, -⟩ := reproduction_number table1 table1_isAdmissible
  refine ⟨h1, ?_⟩
  rw [h2]
  norm_num [table1]

/-! ### Solutions -/

/-- The constant solution at the disease-free equilibrium solves the model: the hypotheses of the
invariance and attraction statements of `reproduction_number` are satisfiable. -/
theorem hasDerivAt_const_dfe (t : ℝ) :
    HasDerivAt (fun _ : ℝ => dfe table1) (field table1 ((fun _ : ℝ => dfe table1) t)) t := by
  have h := ((reproduction_number table1 table1_isAdmissible).2.2.2.2.2.1 (dfe table1)).2 rfl
  rw [h.1]
  exact hasDerivAt_const t _

/-- The constant solution at the disease-free equilibrium stays in `Ω`, by `reproduction_number`. -/
example (T t : ℝ) (ht : t ∈ Icc 0 T) : dfe table1 ∈ feasibleRegion table1 :=
  (reproduction_number table1 table1_isAdmissible).2.2.2.1 (fun _ => dfe table1) T
    (fun s _ => hasDerivAt_const_dfe s) dfe_mem_feasibleRegion t ht

/-- The curve started at `(S, V, C, I, R, M) = (2 Ñ, 0, 0, 0, 0, 0)`, with `Ñ = Λ / μ`, given by
`S(t) = S₀ + (2 Ñ - S₀) e^{-(μ + ν₀) t}` with `S₀ = Λ / (μ + ν₀)`, `N(t) = Ñ (1 + e^{-μ t})`,
`V = N - S` and `C = I = R = M = 0`. For admissible parameters it is a disease-free solution
(`hasDerivAt_escapingSolution`) that starts, and stays, outside `Ω` (the example below). -/
noncomputable def escapingSolution (p : Parameters) (t : ℝ) : Fin 6 → ℝ :=
  ![p.Λ / (p.μ + p.ν₀) + (2 * (p.Λ / p.μ) - p.Λ / (p.μ + p.ν₀)) *
      Real.exp (-((p.μ + p.ν₀) * t)),
    p.Λ / p.μ * (1 + Real.exp (-(p.μ * t))) - (p.Λ / (p.μ + p.ν₀) +
      (2 * (p.Λ / p.μ) - p.Λ / (p.μ + p.ν₀)) * Real.exp (-((p.μ + p.ν₀) * t))), 0, 0, 0, 0]

/-- For admissible parameters, `escapingSolution` solves the model at every time. -/
theorem hasDerivAt_escapingSolution {p : Parameters} (hp : p.IsAdmissible) (t : ℝ) :
    HasDerivAt (escapingSolution p) (field p (escapingSolution p t)) t := by
  have hμ := hp.μ_pos
  have hμν : 0 < p.μ + p.ν₀ := add_pos hp.μ_pos hp.ν₀_pos
  have hS : HasDerivAt (fun t => p.Λ / (p.μ + p.ν₀) + (2 * (p.Λ / p.μ) - p.Λ / (p.μ + p.ν₀)) *
      Real.exp (-((p.μ + p.ν₀) * t)))
      ((2 * (p.Λ / p.μ) - p.Λ / (p.μ + p.ν₀)) *
        (Real.exp (-((p.μ + p.ν₀) * t)) * (-(p.μ + p.ν₀)))) t := by
    have := (((hasDerivAt_id t).const_mul (p.μ + p.ν₀)).neg.exp).const_mul
      (2 * (p.Λ / p.μ) - p.Λ / (p.μ + p.ν₀))
    simpa using this.const_add (p.Λ / (p.μ + p.ν₀))
  have hN : HasDerivAt (fun t => p.Λ / p.μ * (1 + Real.exp (-(p.μ * t))))
      (p.Λ / p.μ * (Real.exp (-(p.μ * t)) * (-p.μ))) t := by
    have := (((hasDerivAt_id t).const_mul p.μ).neg.exp).const_add 1
    simpa using this.const_mul (p.Λ / p.μ)
  refine hasDerivAt_pi.2 fun i => ?_
  fin_cases i
  · refine hS.congr_deriv ?_
    simp [field, forceOfInfection, escapingSolution]
    field_simp
    ring
  · refine (hN.sub hS).congr_deriv ?_
    simp [field, escapingSolution]
    field_simp
    ring
  all_goals
    refine (hasDerivAt_const t (0 : ℝ)).congr_deriv ?_
    simp [field, forceOfInfection, escapingSolution]

/-- For admissible parameters, the total population along `escapingSolution` is
`Ñ (1 + e^{-μ t}) > Ñ` at every time, so the solution never enters `Ω`, although it starts with
nonnegative compartments and `N > 0` and `reproduction_number` brings it within any `η > 0` of
`Ω`'s bounds. -/
example {p : Parameters} (hp : p.IsAdmissible) (t : ℝ) :
    escapingSolution p t ∉ feasibleRegion p := by
  rintro ⟨-, -, -, hN⟩
  have hNt : totalPopulation (escapingSolution p t) = p.Λ / p.μ * (1 + Real.exp (-(p.μ * t))) := by
    simp [totalPopulation, escapingSolution]
  rw [hNt] at hN
  have hΛμ : 0 < p.Λ / p.μ := div_pos hp.Λ_pos hp.μ_pos
  nlinarith [Real.exp_pos (-(p.μ * t))]

/-- For admissible parameters, `escapingSolution` starts with nonnegative compartments and index
and `N = 2 Ñ > 0`, so the attraction statement of `reproduction_number` applies to it: eventually
`N ≤ Ñ + η`, for every `η > 0`. -/
example {p : Parameters} (hp : p.IsAdmissible) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ t in atTop, totalPopulation (escapingSolution p t) ≤ p.Λ / p.μ + η := by
  have h0 : ∀ i, 0 ≤ escapingSolution p 0 i := by
    intro i
    fin_cases i <;> simp [escapingSolution]
    · exact (div_pos hp.Λ_pos hp.μ_pos).le
    · linarith
  have hN0 : 0 < totalPopulation (escapingSolution p 0) := by
    simp [totalPopulation, escapingSolution]
    have := div_pos hp.Λ_pos hp.μ_pos
    linarith
  filter_upwards [(reproduction_number p hp).2.2.2.2.1 (escapingSolution p)
    (fun t _ => hasDerivAt_escapingSolution hp t) h0 hN0 η hη] with t ht
  exact ht.2.2.2

end DomainsTest.Biology.Epidemiology.CarrierInformationVaccination
