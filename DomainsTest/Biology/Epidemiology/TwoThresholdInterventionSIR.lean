/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.TwoThresholdInterventionSIR
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Tests for the SIR model with a two-threshold intervention policy

Parameters: `ρ = 1/3`, `R₀nat = 5`, `R₀int = 2`, so `E_nat = (4/15, 1/5)` and
`E_int = (1/6, 1/2)`. The four threshold pairs `(Inat, Iint)` are `(3/16, 1/4)` (no endemic
equilibrium), `(3/16, 3/10)` (only `E_nat`), `(1/8, 1/4)` (only `E_int`) and `(1/8, 3/10)`
(both).

* values of `infectedRate`, `susceptibleRate`, `endemicInfected`, `endemicSusceptible`,
  `endemic`, `jacobian`, `lyapunov` and `activeR₀`, computed from their definitions;
* `IsEquilibrium` at `E_nat`, and two points where exactly one rate vanishes;
* `IsSolutionWith`: the constant endemic solution, an explicit solution whose reproduction number
  jumps from `2` to `0` at time `1` (it has a corner there), and three non-solutions: a
  discontinuous infected density, a discontinuous susceptible density, and a constant pair that
  balances the flow for `t > 0` but not at `t = 0`;
* `Policy`: each of its seven inequalities excludes its boundary value;
* `IsIntervening`, `reproductionNumber`, `IsSwitchedSolution`, `IsSwitchedEquilibrium` and
  `endemicEquilibria` evaluated from their definitions;
* `reproductionNumber` along two infected densities that cross a threshold and come back between
  the thresholds: the relay keeps the state that the crossing gave it;
* the four cases of the proposition, the focus criterion, the comparison of the two endemic
  equilibria and the stability statement applied to these parameters, and the packaged
  proposition `switchedSystem_equilibria`.
-/

@[expose] public section

open Set Filter Real
open scoped Topology Matrix

namespace DomainsTest.Biology.Epidemiology.TwoThresholdInterventionSIR

open Domains.Biology.Epidemiology.TwoThresholdInterventionSIR
open MathlibExt.Analysis.Control.NonIdealRelay

/-! ### The normalized SIR model -/

/-- `infectedRate 3 (1/2) (1/5) = 3 · (1/5) · (1/2) - 1/2 = -1/5`. -/
example : infectedRate 3 (1 / 2) (1 / 5) = -1 / 5 := by norm_num [infectedRate]

/-- `susceptibleRate 3 (1/3) (1/2) (1/5) = -3/10 - 1/15 + 1/3 = -1/30`. -/
example : susceptibleRate 3 (1 / 3) (1 / 2) (1 / 5) = -1 / 30 := by norm_num [susceptibleRate]

/-- `I* = (1 - 1/5) · (1/3) = 4/15` and `S* = 1/5` for `R₀ = 5`, `ρ = 1/3`. -/
example : endemic 5 (1 / 3) = (4 / 15, 1 / 5) := by
  norm_num [endemic, endemicInfected, endemicSusceptible]

/-- `I* = 1/6` and `S* = 1/2` for `R₀ = 2`, `ρ = 1/3`. -/
example : endemicInfected 2 (1 / 3) = 1 / 6 ∧ endemicSusceptible 2 = 1 / 2 := by
  norm_num [endemicInfected, endemicSusceptible]

/-- `E_nat = (4/15, 1/5)` is an equilibrium of the flow with `R₀ = 5`, `ρ = 1/3`. -/
example : IsEquilibrium 5 (1 / 3) (4 / 15) (1 / 5) := by
  norm_num [IsEquilibrium, infectedRate, susceptibleRate]

/-- At `(1/2, 1/5)` the infection rate vanishes (`R₀ S = 1`) but the susceptible rate does not. -/
example : ¬ IsEquilibrium 5 (1 / 3) (1 / 2) (1 / 5) := by
  norm_num [IsEquilibrium, infectedRate, susceptibleRate]

/-- At `(1/15, 1/2)` the susceptible rate vanishes but the infection rate is `1/10`. -/
example : ¬ IsEquilibrium 5 (1 / 3) (1 / 15) (1 / 2) := by
  norm_num [IsEquilibrium, infectedRate, susceptibleRate]

/-- The Jacobian at `(1/2, 1/5)` for `R₀ = 3`, `ρ = 1/3` has four distinct entries. -/
example : jacobian 3 (1 / 3) (1 / 2) (1 / 5) = !![-2 / 5, 3 / 2; -3 / 5, -11 / 6] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [jacobian]

/-- `V(4/15, 2/5) = 0 + (2/5 - 1/5 - (1/5) log 2)` for `R₀ = 5`, `ρ = 1/3`. -/
example : lyapunov 5 (1 / 3) (4 / 15) (2 / 5) = (1 - log 2) / 5 := by
  norm_num [lyapunov, MathlibExt.Biology.Epidemiology.SEIRVital.volterra, endemicInfected,
    endemicSusceptible]
  ring

/-- `V(8/15, 1/5) = (8/15 - 4/15 - (4/15) log 2) + 0` for `R₀ = 5`, `ρ = 1/3`. -/
example : lyapunov 5 (1 / 3) (8 / 15) (1 / 5) = 4 * (1 - log 2) / 15 := by
  norm_num [lyapunov, MathlibExt.Biology.Epidemiology.SEIRVital.volterra, endemicInfected,
    endemicSusceptible]
  ring

/-! ### Solutions -/

/-- The constant trajectory at `E_nat` solves the flow with `R₀ = 5`, `ρ = 1/3`. -/
example : IsSolutionWith (fun _ => 5) (1 / 3) (fun _ => 4 / 15) (fun _ => 1 / 5) := by
  refine ⟨continuousOn_const, continuousOn_const, fun t _ => ?_, fun t _ => ?_⟩
  · have : infectedRate 5 (4 / 15) (1 / 5) = 0 := by norm_num [infectedRate]
    rw [this]
    exact hasDerivWithinAt_const _ _ _
  · have : susceptibleRate 5 (1 / 3) (4 / 15) (1 / 5) = 0 := by norm_num [susceptibleRate]
    rw [this]
    exact hasDerivWithinAt_const _ _ _

/-- The reproduction number of the corner solution: `2` before time `1`, `0` from time `1`. -/
noncomputable def cornerR (t : ℝ) : ℝ := if t < 1 then 2 else 0

/-- The infected density of the corner solution: `1/2` up to time `1`, then `e^{-(t-1)} / 2`. -/
noncomputable def cornerI (t : ℝ) : ℝ := min (1 / 2) (exp (-(t - 1)) / 2)

private theorem cornerI_of_lt {t : ℝ} (ht : t < 1) : cornerI t = 1 / 2 := by
  have : 1 ≤ exp (-(t - 1)) := one_le_exp (by linarith)
  exact min_eq_left (by linarith)

private theorem cornerI_of_le {t : ℝ} (ht : 1 ≤ t) : cornerI t = exp (-(t - 1)) / 2 := by
  have : exp (-(t - 1)) ≤ 1 := exp_le_one_iff.2 (by linarith)
  exact min_eq_right (by linarith)

private theorem hasDerivWithinAt_cornerI (t : ℝ) :
    HasDerivWithinAt cornerI (if t < 1 then 0 else -(exp (-(t - 1)) / 2)) (Ici t) t := by
  split_ifs with ht
  · refine (hasDerivWithinAt_const t (Ici t) (1 / 2 : ℝ)).congr_of_eventuallyEq ?_
      (cornerI_of_lt ht)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht)] with s hs
    exact cornerI_of_lt hs
  · have hd : HasDerivAt (fun s => exp (-(s - 1)) / 2) (-(exp (-(t - 1)) / 2)) t := by
      have := ((Real.hasDerivAt_exp _).comp t ((hasDerivAt_id t).sub_const 1).fun_neg).div_const 2
      exact this.congr_deriv (by simp only [id]; ring)
    refine hd.hasDerivWithinAt.congr (fun s hs => cornerI_of_le (le_trans (not_lt.1 ht) hs))
      (cornerI_of_le (not_lt.1 ht))

/-- **A solution with a jump in the reproduction number.** With `ρ = 1`, `R(t) = 2` for `t < 1`
and `R(t) = 0` for `t ≥ 1`, the pair `I(t) = min (1/2) (e^{-(t-1)} / 2)`, `S = 1 - I` is a
solution; `I` has right derivative `0` before time `1` and `-1/2` at time `1`. -/
example : IsSolutionWith cornerR 1 cornerI (fun t => 1 - cornerI t) := by
  have hc : Continuous cornerI := by unfold cornerI; fun_prop
  refine ⟨hc.continuousOn, (continuous_const.sub hc).continuousOn, fun t _ => ?_, fun t _ => ?_⟩
  · convert hasDerivWithinAt_cornerI t using 1
    unfold cornerR infectedRate
    split_ifs with ht
    · rw [cornerI_of_lt ht]; norm_num
    · rw [cornerI_of_le (not_lt.1 ht)]; ring
  · convert (hasDerivWithinAt_cornerI t).const_sub 1 using 1
    unfold cornerR susceptibleRate
    split_ifs with ht
    · rw [cornerI_of_lt ht]; norm_num
    · rw [cornerI_of_le (not_lt.1 ht)]; ring

/-- An infected density that jumps from `0` to `1` at time `1` is not a solution, although it has
the right derivative `-I` of the flow with `R = 0`, `S = 1` at every `t ≥ 0`. -/
example : ¬ IsSolutionWith (fun _ => 0) (1 / 2) (fun t => if t < 1 then 0 else exp (-(t - 1)))
    (fun _ => 1) := by
  intro h
  have hc := (h.continuousOn_infected.continuousAt (Ici_mem_nhds one_pos)).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Iio 1))
  have h0 : Tendsto (fun t : ℝ => if t < 1 then 0 else exp (-(t - 1))) (𝓝[<] 1) (𝓝 0) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin] with s hs
      simp [show s < 1 from hs])
  have := tendsto_nhds_unique hc h0
  norm_num at this

/-- A susceptible density that jumps from `1` to `2` at time `1` is not a solution, although it
has right derivative `0` everywhere, as the flow with `ρ = 0` and `I = 0` requires. -/
example : ¬ IsSolutionWith (fun _ => 2) 0 (fun _ => 0) (fun t => if t < 1 then 1 else 2) := by
  intro h
  have hc := (h.continuousOn_susceptible.continuousAt (Ici_mem_nhds one_pos)).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Iio 1))
  have h1 : Tendsto (fun t : ℝ => if t < 1 then (1 : ℝ) else 2) (𝓝[<] 1) (𝓝 1) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin] with s hs
      simp [show s < 1 from hs])
  have := tendsto_nhds_unique hc h1
  norm_num at this

/-- The constant pair `(1/4, 1/2)` balances the flow with `R₀ = 2`, `ρ = 1/2`, but not with
`R₀ = 5`; it is not a solution when the reproduction number is `5` at time `0` only. -/
example : ¬ IsSolutionWith (fun t => if t = 0 then 5 else 2) (1 / 2) (fun _ => 1 / 4)
    (fun _ => 1 / 2) := by
  intro h
  have := (uniqueDiffWithinAt_Ici 0).eq_deriv _ (h.hasDerivWithinAt_infected 0 le_rfl)
    (hasDerivWithinAt_const 0 (Ici 0) (1 / 4 : ℝ))
  norm_num [infectedRate] at this

/-! ### The policy -/

/-- A policy with `ρ = 1/3`, `R₀nat = 5`, `R₀int = 2` and thresholds `Inat = a`, `Iint = b`. -/
noncomputable def pol (a b : ℝ) (ha : 0 < a) (hab : a < b) (hb : b < 1) : Policy :=
  ⟨1 / 3, 5, 2, a, b, by norm_num, by norm_num, by norm_num, by norm_num, ha, hab, hb⟩

/-- Thresholds `(3/16, 1/4)`: `I*_int = 1/6 < Inat` and `Iint < I*_nat = 4/15`. -/
noncomputable def P1 : Policy := pol (3 / 16) (1 / 4) (by norm_num) (by norm_num) (by norm_num)

/-- Thresholds `(3/16, 3/10)`: `I*_int < Inat` and `I*_nat < Iint`. -/
noncomputable def P2 : Policy := pol (3 / 16) (3 / 10) (by norm_num) (by norm_num) (by norm_num)

/-- Thresholds `(1/8, 1/4)`: `Inat < I*_int` and `Iint < I*_nat`. -/
noncomputable def P3 : Policy := pol (1 / 8) (1 / 4) (by norm_num) (by norm_num) (by norm_num)

/-- Thresholds `(1/8, 3/10)`: `Inat < I*_int` and `I*_nat < Iint`. -/
noncomputable def P4 : Policy := pol (1 / 8) (3 / 10) (by norm_num) (by norm_num) (by norm_num)

/-- `ρ > 0` is required. -/
example : ¬ ∃ p : Policy, p.ρ = 0 := fun ⟨p, h⟩ => by linarith [p.ρ_pos]

/-- `ρ < 1` is required. -/
example : ¬ ∃ p : Policy, p.ρ = 1 := fun ⟨p, h⟩ => by linarith [p.ρ_lt_one]

/-- `R₀int > 1` is required. -/
example : ¬ ∃ p : Policy, p.R₀int = 1 := fun ⟨p, h⟩ => by linarith [p.one_lt_R₀int]

/-- `R₀int < R₀nat` is required. -/
example : ¬ ∃ p : Policy, p.R₀int = p.R₀nat := fun ⟨p, h⟩ => by linarith [p.R₀int_lt_R₀nat]

/-- `Inat > 0` is required. -/
example : ¬ ∃ p : Policy, p.Inat = 0 := fun ⟨p, h⟩ => by linarith [p.Inat_pos]

/-- `Inat < Iint` is required. -/
example : ¬ ∃ p : Policy, p.Inat = p.Iint := fun ⟨p, h⟩ => by linarith [p.Inat_lt_Iint]

/-- `Iint < 1` is required. -/
example : ¬ ∃ p : Policy, p.Iint = 1 := fun ⟨p, h⟩ => by linarith [p.Iint_lt_one]

/-- `activeR₀` is `R₀int = 2` in the intervention state and `R₀nat = 5` otherwise. -/
example : activeR₀ P4 true = 2 ∧ activeR₀ P4 false = 5 := by
  norm_num [activeR₀, P4, pol]

/-- With `Iint = 3/10`, the constant input `3/10` starts the intervention at once. -/
example : IsIntervening P4 false (fun _ => 3 / 10) 0 :=
  (isOn_const_iff le_rfl).2 (Or.inl (by norm_num [P4, pol]))

/-- With `Inat = 1/8`, the constant input `1/8` revokes an initial intervention at once. -/
example : ¬ IsIntervening P4 true (fun _ => 1 / 8) 0 := fun h => by
  rcases (isOn_const_iff le_rfl).1 h with h | h
  · norm_num [P4, pol] at h
  · norm_num [P4, pol] at h

/-- The constant input `1/5 ∈ (Inat, Iint)` keeps an initial intervention on. -/
example : IsIntervening P4 true (fun _ => 1 / 5) 7 :=
  (isOn_const_iff (by norm_num)).2 (Or.inr ⟨rfl, by norm_num [P4, pol]⟩)

/-- The constant input `1/5 ∈ (Inat, Iint)` never starts the intervention. -/
example : ¬ IsIntervening P4 false (fun _ => 1 / 5) 7 := fun h => by
  rcases (isOn_const_iff (by norm_num)).1 h with h | h
  · norm_num [P4, pol] at h
  · exact Bool.false_ne_true h.1

/-- `reproductionNumber` is `R₀int = 2` under intervention and `R₀nat = 5` otherwise. -/
example : reproductionNumber P4 false (fun _ => 3 / 10) 0 = 2 ∧
    reproductionNumber P4 false (fun _ => 1 / 5) 0 = 5 := by
  constructor
  · have : IsIntervening P4 false (fun _ => 3 / 10) 0 :=
      (isOn_const_iff le_rfl).2 (Or.inl (by norm_num [P4, pol]))
    simp only [reproductionNumber, this, ↓reduceIte]
    norm_num [P4, pol]
  · have : ¬ IsIntervening P4 false (fun _ => 1 / 5) 0 := fun h => by
      rcases (isOn_const_iff le_rfl).1 h with h | h
      · norm_num [P4, pol] at h
      · exact Bool.false_ne_true h.1
    simp only [reproductionNumber, this, ↓reduceIte]
    norm_num [P4, pol]

/-- An infected density that rises from `1/10` to `Iint = 3/10` at time `1/5` and then falls
back to `1/5 ∈ (Inat, Iint)`: the intervention started at time `1/5` is still on at time `3/10`,
so the reproduction number there is `R₀int = 2`. -/
example : reproductionNumber P4 false (fun s => 3 / 10 - |s - 1 / 5|) (3 / 10) = 2 := by
  have hon : IsIntervening P4 false (fun s => 3 / 10 - |s - 1 / 5|) (3 / 10) :=
    Or.inl ⟨1 / 5, ⟨by norm_num, by norm_num⟩, by norm_num [P4, pol], fun τ hτ => by
      simp only
      rw [abs_of_pos (by linarith [hτ.1])]
      norm_num [P4, pol]
      linarith [hτ.2]⟩
  simp only [reproductionNumber, hon, ↓reduceIte]
  norm_num [P4, pol]

/-- An infected density that starts at `1/5`, falls to `Inat = 1/8` at time `3/40` and rises
back to `1/5` at time `3/20`: the initial intervention was revoked at time `3/40` and is still
off at time `3/20`, so the reproduction number there is `R₀nat = 5`. -/
example : reproductionNumber P4 true (fun s => 1 / 8 + |s - 3 / 40|) (3 / 20) = 5 := by
  have hoff : ¬ IsIntervening P4 true (fun s => 1 / 8 + |s - 3 / 40|) (3 / 20) := by
    rintro (⟨t₁, ht₁, hβ, -⟩ | ⟨-, hα⟩)
    · have : |t₁ - 3 / 40| ≤ 3 / 40 := abs_le.2 ⟨by linarith [ht₁.1], by linarith [ht₁.2]⟩
      norm_num [P4, pol] at hβ
      linarith
    · have := hα (3 / 40) ⟨by norm_num, by norm_num⟩
      norm_num [P4, pol] at this
  simp only [reproductionNumber, hoff, ↓reduceIte]
  norm_num [P4, pol]

private theorem not_isIntervening_nat {t : ℝ} (ht : 0 ≤ t) :
    ¬ IsIntervening P4 false (fun _ => 4 / 15) t := fun h => by
  rcases (isOn_const_iff ht).1 h with h | h
  · norm_num [P4, pol] at h
  · exact Bool.false_ne_true h.1

/-- The constant trajectory at `E_nat` with the intervention off solves the switched system for
the thresholds `(1/8, 3/10)`. -/
theorem isSwitchedSolution_nat :
    IsSwitchedSolution P4 false (fun _ => 4 / 15) (fun _ => 1 / 5) := by
  refine ⟨continuousOn_const, continuousOn_const, fun t ht => ?_, fun t ht => ?_⟩
  · have : infectedRate (reproductionNumber P4 false (fun _ => 4 / 15) t) (4 / 15) (1 / 5) = 0 := by
      simp only [reproductionNumber, not_isIntervening_nat ht, ↓reduceIte]
      norm_num [infectedRate, P4, pol]
    rw [this]
    exact hasDerivWithinAt_const _ _ _
  · have : susceptibleRate (reproductionNumber P4 false (fun _ => 4 / 15) t) P4.ρ (4 / 15)
        (1 / 5) = 0 := by
      simp only [reproductionNumber, not_isIntervening_nat ht, ↓reduceIte]
      norm_num [susceptibleRate, P4, pol]
    rw [this]
    exact hasDerivWithinAt_const _ _ _

/-- With the intervention initially on, the relay stays on at `I = 4/15 > Inat`, so the constant
trajectory at `E_nat` is not a solution. -/
example : ¬ IsSwitchedSolution P4 true (fun _ => 4 / 15) (fun _ => 1 / 5) := by
  intro h
  have hon : IsIntervening P4 true (fun _ => 4 / 15) 0 :=
    (isOn_const_iff le_rfl).2 (Or.inr ⟨rfl, by norm_num [P4, pol]⟩)
  have := (uniqueDiffWithinAt_Ici 0).eq_deriv _ (h.hasDerivWithinAt_infected 0 le_rfl)
    (hasDerivWithinAt_const 0 (Ici 0) (4 / 15 : ℝ))
  simp only [reproductionNumber, hon, ↓reduceIte] at this
  norm_num [infectedRate, P4, pol] at this

/-- `E_nat` with the intervention off is an equilibrium of the switched system. -/
theorem isSwitchedEquilibrium_nat : IsSwitchedEquilibrium P4 false (4 / 15) (1 / 5) :=
  ⟨isSwitchedSolution_nat, fun _ ht => iff_of_false (not_isIntervening_nat ht) Bool.false_ne_true⟩

/-- `E_int = (1/6, 1/2)` with the intervention on is an equilibrium of the switched system. -/
theorem isSwitchedEquilibrium_int : IsSwitchedEquilibrium P4 true (1 / 6) (1 / 2) := by
  have hon : ∀ t, 0 ≤ t → IsIntervening P4 true (fun _ => 1 / 6) t := fun t ht =>
    (isOn_const_iff ht).2 (Or.inr ⟨rfl, by norm_num [P4, pol]⟩)
  refine ⟨⟨continuousOn_const, continuousOn_const, fun t ht => ?_, fun t ht => ?_⟩,
    fun t ht => iff_of_true (hon t ht) rfl⟩
  · have : infectedRate (reproductionNumber P4 true (fun _ => 1 / 6) t) (1 / 6) (1 / 2) = 0 := by
      simp only [reproductionNumber, hon t ht, ↓reduceIte]
      norm_num [infectedRate, P4, pol]
    rw [this]
    exact hasDerivWithinAt_const _ _ _
  · have : susceptibleRate (reproductionNumber P4 true (fun _ => 1 / 6) t) P4.ρ (1 / 6)
        (1 / 2) = 0 := by
      simp only [reproductionNumber, hon t ht, ↓reduceIte]
      norm_num [susceptibleRate, P4, pol]
    rw [this]
    exact hasDerivWithinAt_const _ _ _

/-- `(0, 1)` is an equilibrium of every flow, but the relay cannot stay in the intervention state
at `I = 0 < Inat`. -/
example : ¬ IsSwitchedEquilibrium P4 true 0 1 := fun h => by
  have := (h.2 0 le_rfl).2 rfl
  rcases (isOn_const_iff le_rfl).1 this with h | h
  · norm_num [P4, pol] at h
  · norm_num [P4, pol] at h

/-- At `(1/5, 1/5)` the relay stays off (`1/5 < Iint`), but the susceptible rate is `1/15`. -/
example : ¬ IsSwitchedEquilibrium P4 false (1 / 5) (1 / 5) := fun h => by
  have hoff : ¬ IsIntervening P4 false (fun _ => 1 / 5) 0 := fun h' => by
    rcases (isOn_const_iff le_rfl).1 h' with h' | h'
    · norm_num [P4, pol] at h'
    · exact Bool.false_ne_true h'.1
  have := (uniqueDiffWithinAt_Ici 0).eq_deriv _ (h.1.hasDerivWithinAt_susceptible 0 le_rfl)
    (hasDerivWithinAt_const 0 (Ici 0) (1 / 5 : ℝ))
  simp only [reproductionNumber, hoff, ↓reduceIte] at this
  norm_num [susceptibleRate, P4, pol] at this

/-- `E_int = (1/6, 1/2)` with the intervention off is not an equilibrium: the relay stays off at
`1/6 < Iint`, and the flow with `R₀nat = 5` has infection rate `1/4` there. -/
example : ¬ IsSwitchedEquilibrium P4 false (1 / 6) (1 / 2) := fun h => by
  have hoff : ¬ IsIntervening P4 false (fun _ => 1 / 6) 0 := fun h' => by
    rcases (isOn_const_iff le_rfl).1 h' with h' | h'
    · norm_num [P4, pol] at h'
    · exact Bool.false_ne_true h'.1
  have := (uniqueDiffWithinAt_Ici 0).eq_deriv _ (h.1.hasDerivWithinAt_infected 0 le_rfl)
    (hasDerivWithinAt_const 0 (Ici 0) (1 / 6 : ℝ))
  simp only [reproductionNumber, hoff, ↓reduceIte] at this
  norm_num [infectedRate, P4, pol] at this

/-- The infection-free point `(0, 1)` is not an endemic equilibrium. -/
example : ((0 : ℝ), (1 : ℝ)) ∉ endemicEquilibria P4 := fun h => lt_irrefl _ h.1

/-- `E_nat` (relay off) and `E_int` (relay on) are endemic equilibria for `(1/8, 3/10)`. -/
example : ((4 : ℝ) / 15, (1 : ℝ) / 5) ∈ endemicEquilibria P4 ∧
    ((1 : ℝ) / 6, (1 : ℝ) / 2) ∈ endemicEquilibria P4 :=
  ⟨⟨by norm_num, false, isSwitchedEquilibrium_nat⟩, ⟨by norm_num, true, isSwitchedEquilibrium_int⟩⟩

/-! ### The main theorems at these parameters -/

/-- No endemic equilibrium for the thresholds `(3/16, 1/4)`. -/
example : endemicEquilibria P1 = ∅ :=
  endemicEquilibria_eq_empty P1 (by norm_num [P1, pol, endemicInfected])
    (by norm_num [P1, pol, endemicInfected])

/-- Only `E_nat` for the thresholds `(3/16, 3/10)`. -/
example : endemicEquilibria P2 = {endemic 5 (1 / 3)} :=
  endemicEquilibria_eq_nat P2 (by norm_num [P2, pol, endemicInfected])
    (by norm_num [P2, pol, endemicInfected])

/-- Only `E_int` for the thresholds `(1/8, 1/4)`. -/
example : endemicEquilibria P3 = {endemic 2 (1 / 3)} :=
  endemicEquilibria_eq_int P3 (by norm_num [P3, pol, endemicInfected])
    (by norm_num [P3, pol, endemicInfected])

/-- Both `E_nat` and `E_int`, distinct, for the thresholds `(1/8, 3/10)`. -/
example : endemicEquilibria P4 = {endemic 5 (1 / 3), endemic 2 (1 / 3)} ∧
    endemic 5 (1 / 3) ≠ endemic 2 (1 / 3) :=
  endemicEquilibria_eq_pair P4 (by norm_num [P4, pol, endemicInfected])
    (by norm_num [P4, pol, endemicInfected])

/-- For `R₀ = 5`, `ρ = 1/3`: `ρ R₀² = 25/3 < 16 = 4 (R₀ - 1)`, so `E` is a focus. -/
example : ∀ z : ℝ, (jacobian 5 (1 / 3) (endemicInfected 5 (1 / 3)) (endemicSusceptible 5) -
    z • 1).det ≠ 0 :=
  (forall_det_jacobian_endemic_sub_ne_zero_iff (by norm_num) (by norm_num)).2 (by norm_num)

/-- For `R₀ = 5`, `ρ = 9/10`: `ρ R₀² = 45/2 > 16`, so the linearization has a real eigenvalue. -/
example : ∃ z : ℝ, (jacobian 5 (9 / 10) (endemicInfected 5 (9 / 10)) (endemicSusceptible 5) -
    z • 1).det = 0 := by
  by_contra h
  push Not at h
  have := (forall_det_jacobian_endemic_sub_ne_zero_iff (by norm_num) (by norm_num)).1 h
  norm_num at this

/-- The comparison of the endemic equilibria: `1/5 < 1/2`, `1/6 < 4/15` and
`1 - 1/6 - 1/2 = 1/3 < 8/15 = 1 - 4/15 - 1/5`. -/
example : endemicSusceptible 5 < endemicSusceptible 2 ∧
    endemicInfected 2 (1 / 3) < endemicInfected 5 (1 / 3) ∧
    1 - endemicInfected 2 (1 / 3) - endemicSusceptible 2 <
      1 - endemicInfected 5 (1 / 3) - endemicSusceptible 5 :=
  endemic_int_compare P4

/-- Stability of both endemic equilibria for the thresholds `(1/8, 3/10)`. -/
example : ∀ x ∈ endemicEquilibria P4, ∃ r, IsSwitchedEquilibrium P4 r x.1 x.2 ∧
    (∀ ε > 0, ∃ δ > 0, ∀ I S : ℝ → ℝ, IsSwitchedSolution P4 r I S →
      dist (I 0, S 0) x < δ → ∀ t, 0 ≤ t → dist (I t, S t) x < ε) ∧
    ∃ δ > 0, ∀ I S : ℝ → ℝ, IsSwitchedSolution P4 r I S → dist (I 0, S 0) x < δ →
      Tendsto (fun t => (I t, S t)) atTop (𝓝 x) :=
  fun _ hx => stable_of_mem_endemicEquilibria P4 hx

/-- The packaged proposition: its bistable case for the thresholds `(1/8, 3/10)`, and its
infection-free saddle with eigenvalues `R₀nat - 1 = 4` and `-ρ = -1/3`. -/
example : (endemicEquilibria P4 = {endemic 5 (1 / 3), endemic 2 (1 / 3)} ∧
      endemic 5 (1 / 3) ≠ endemic 2 (1 / 3)) ∧
    0 < P4.R₀nat - 1 ∧ -P4.ρ < 0 :=
  ⟨(switchedSystem_equilibria P4).2.2.2.2.1 (by norm_num [P4, pol, endemicInfected])
      (by norm_num [P4, pol, endemicInfected]),
    (switchedSystem_equilibria P4).1.2.2.2.1, (switchedSystem_equilibria P4).1.2.2.2.2.2⟩

end DomainsTest.Biology.Epidemiology.TwoThresholdInterventionSIR
