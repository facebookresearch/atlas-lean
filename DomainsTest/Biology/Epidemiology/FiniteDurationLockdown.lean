/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.FiniteDurationLockdown

/-!
# Tests for the controlled SIR model with a lockdown window

* Non-vacuity witnesses of `IsSolution`: a permanent complete lockdown (`u ≡ 0`, `β = 2`,
  `γ = 1`) with `S ≡ 1/2` and `I(t) = e^{-t}/4`, and the no-transmission solution (`β = 0`)
  under every input, in particular under a bang-bang input.
* A constant infectious fraction is not a solution under complete lockdown with `γ = 1`.
* The bang-bang input at its switching times, membership and non-membership in the lockdown
  inputs, and the herd-immunity threshold and first integral at sample values.
* The switching function: `-3` for a constant trajectory with `α = 1/2`, `γ = 2`, `D = 3`, and
  `0` for the decay `I(t) = e^{-t}` under a complete lockdown.
* An attainable final susceptible fraction, and the complete-lockdown cost identity combined
  with the final-size characterization.
-/

@[expose] public section

open Set Filter Real MeasureTheory
open scoped Topology

namespace DomainsTest.Biology.Epidemiology.FiniteDurationLockdown

open Domains.Biology.Epidemiology.FiniteDurationLockdown

/-- **Non-vacuity witness: permanent complete lockdown.** With `u ≡ 0`, `β = 2` and `γ = 1`,
`S ≡ 1/2` and `I(t) = e^{-t}/4` solve the controlled SIR system. -/
theorem isSolution_lockdown :
    IsSolution 2 1 (fun _ => 0) (fun _ => 1 / 2) (fun t => exp (-t) / 4) where
  continuousOn_susceptible := continuousOn_const
  continuousOn_infected := (by fun_prop : Continuous fun t : ℝ => exp (-t) / 4).continuousOn
  intervalIntegrable_incidence t _ := by simp
  susceptible_eq t _ := by simp
  infected_eq t _ := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => exp (-s) / 4)
      (fun s _ => ((hasDerivAt_neg s).exp.div_const 4).congr_deriv (by ring))
      ((by fun_prop : Continuous fun s : ℝ => 0 * 2 * (1 / 2) * (exp (-s) / 4) -
        1 * (exp (-s) / 4)).intervalIntegrable _ _)]
    ring

/-- **Non-vacuity witness without transmission.** With `β = 0` and `γ = 1`, `S ≡ 1/2` and
`I(t) = e^{-t}` solve the controlled SIR system under every input `u`. -/
theorem isSolution_noTransmission (u : ℝ → ℝ) :
    IsSolution 0 1 u (fun _ => 1 / 2) (fun t => exp (-t)) where
  continuousOn_susceptible := continuousOn_const
  continuousOn_infected := (by fun_prop : Continuous fun t : ℝ => exp (-t)).continuousOn
  intervalIntegrable_incidence t _ := by simp
  susceptible_eq t _ := by simp
  infected_eq t _ := by
    simp only [mul_zero, zero_mul, zero_sub, one_mul]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => exp (-s))
      (f' := fun s => -exp (-s)) (fun s _ => (hasDerivAt_neg s).exp.congr_deriv (by ring))
      ((by fun_prop : Continuous fun s : ℝ => -exp (-s)).intervalIntegrable _ _)]
    ring

/-- A constant infectious fraction `I ≡ 1/4` does not solve the system under complete lockdown
with `γ = 1`: at `t = 1` the infectious equation would give `1/4 = 0`. -/
example : ¬ IsSolution 2 1 (fun _ => 0) (fun _ => 1 / 2) (fun _ => 1 / 4) := fun h => by
  have := h.infected_eq 1 zero_le_one
  norm_num [intervalIntegral.integral_const] at this

/-- The bang-bang input on `[1, 3)` with intensity `1/2` at the times `0, 1, 2, 3`. -/
example : bangBang (1 / 2) 1 3 0 = 1 ∧ bangBang (1 / 2) 1 3 1 = 1 / 2 ∧
    bangBang (1 / 2) 1 3 2 = 1 / 2 ∧ bangBang (1 / 2) 1 3 3 = 1 :=
  ⟨bangBang_of_notMem (by norm_num), bangBang_of_mem (by norm_num), bangBang_of_mem (by norm_num),
    bangBang_of_notMem (by norm_num)⟩

/-- With an empty window (`T' < T`) the bang-bang input is identically `1`. -/
example (α t : ℝ) : bangBang α 3 1 t = 1 :=
  bangBang_of_notMem fun h => by linarith [h.1, h.2]

/-- The bang-bang input on `[1, 3)` with intensity `1/2` is a lockdown input. -/
example : bangBang (1 / 2) 1 3 ∈ lockdownInputs (1 / 2) 1 3 :=
  bangBang_mem_lockdownInputs (by norm_num) 1 3

/-- A lockdown below the intensity bound is not admissible: `u_{1,3}` with intensity `1/4` is
not in `U_{1/2,1,3}`. -/
example : bangBang (1 / 4) 1 3 ∉ lockdownInputs (1 / 2) 1 3 := fun h => by
  have := (h.2.1 2 (by norm_num)).1
  rw [bangBang_of_mem (by norm_num)] at this
  norm_num at this

/-- A lockdown outside its window is not admissible: the constant input `1/2` is not in
`U_{1/2,1,3}`, as it is not `1` at time `0`. -/
example : (fun _ : ℝ => (1 / 2 : ℝ)) ∉ lockdownInputs (1 / 2) 1 3 := fun h => by
  have := h.2.2 0 (by norm_num)
  norm_num at this

/-- The input `u ≡ 1` belongs to every `U_{α,T,T'}` with `α ≤ 1`. -/
example (α T T' : ℝ) (hα : α ≤ 1) : (fun _ : ℝ => (1 : ℝ)) ∈ lockdownInputs α T T' :=
  ⟨measurable_const, fun _ _ => ⟨hα, le_rfl⟩, fun _ _ => rfl⟩

/-- The herd-immunity threshold for `β = 4`, `γ = 2` (`R₀ = 2`) is `1/2`. -/
example : herdImmunity 4 2 = 1 / 2 := by norm_num [herdImmunity]

/-- At `S = 1` the logarithmic term of the first integral vanishes: `Φ_R(1, I) = 1 + I`. -/
example (R I : ℝ) : firstIntegral R 1 I = 1 + I := by simp [firstIntegral]

/-- The switching function of a constant trajectory `I ≡ 5` with `γ = 2`, `α = 1/2`, `D = 3` is
`1 - 1 + (1/2 - 1) · 2 · 3 = -3`. -/
example : switchingFunction 2 (1 / 2) 3 (fun _ => 5) 0 = -3 := by
  norm_num [switchingFunction, intervalIntegral.integral_const]

/-- For a complete lockdown on `[1, 3)` the switching function of the decay `I(t) = e^{-t}`
(the no-transmission solution, `γ = 1`) vanishes. -/
example : switchingFunction 1 0 2 (fun t => exp (-t)) 1 = 0 :=
  (isSolution_noTransmission (bangBang 0 1 (1 + 2))).switchingFunction_eq_zero_of_complete_lockdown
    zero_le_one zero_le_two (exp_pos _)

/-- Without transmission, the initial susceptible fraction `1/2` is an attainable final
susceptible fraction for a complete lockdown of duration `2`. -/
example : (1 / 2 : ℝ) ∈ finalSusceptibles 0 1 0 2 (1 / 2) 1 :=
  ⟨1, zero_le_one, _, bangBang_mem_lockdownInputs zero_le_one 1 (1 + 2), _, _,
    isSolution_noTransmission _, rfl, by simp, tendsto_const_nhds⟩

/-- **Final size of a complete lockdown.** Under the bang-bang input of a complete lockdown on
`[T, T + D)`, with `β, γ > 0`, `T, D ≥ 0` and `S(0), I(0) > 0`, the susceptible fraction
converges to `S∞` with `Φ_{R₀}(S∞, 0) = Φ_{R₀}(S(0), I(0)) - (1 - e^{-γ D}) I(T)`. -/
example {β γ T D : ℝ} {S I : ℝ → ℝ} (h : IsSolution β γ (bangBang 0 T (T + D)) S I)
    (hβ : 0 < β) (hγ : 0 < γ) (hT : 0 ≤ T) (hD : 0 ≤ D) (hS₀ : 0 < S 0) (hI₀ : 0 < I 0) :
    ∃ Sinf, Tendsto S atTop (𝓝 Sinf) ∧ firstIntegral (β / γ) Sinf 0 =
      firstIntegral (β / γ) (S 0) (I 0) - (1 - exp (-(γ * D))) * I T := by
  have hp := h.bangBang_pos hT hD hS₀ hI₀ (add_nonneg hT hD)
  obtain ⟨Sinf, hSl, -, -, hΦ, -⟩ := h.finalSize_of_eq_one hβ hγ (add_nonneg hT hD)
    (fun _ ht => bangBang_of_notMem fun h' => lt_asymm ht h'.2) hp.1 hp.2
  exact ⟨Sinf, hSl, hΦ.trans (h.firstIntegral_complete_lockdown_eq hβ.ne' hT hD hS₀)⟩

end DomainsTest.Biology.Epidemiology.FiniteDurationLockdown
