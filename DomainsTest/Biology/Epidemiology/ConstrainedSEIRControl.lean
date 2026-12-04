/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.ConstrainedSEIRControl
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Tests for the constrained SEIR model

Concrete checks of `Domains.Biology.Epidemiology.ConstrainedSEIRControl` with the parameters
`η = 2/5`, `β_min = 1/4`, `β_nom = 1/2`, `γ_nom = 1/10`, `γ_max = 1/3`, `I_max = 3/20`, for which
`γ_nom / β_nom = 1/5` and `γ_nom I_max / η = 3/80`. The definitions are unfolded directly:
parameter validity, admissible and inadmissible inputs, exact trajectories built from
exponentials (each equation term is exercised) and functions that fail one integral equation,
membership in the state set, the box, the disease-free sets, the admissible set (including a
state of `𝕏` from which every trajectory breaks the capacity constraint) and the trimmed
admissible set, and a value of the stage cost.
-/

@[expose] public section

open MeasureTheory Real Set
open Domains.Biology.Epidemiology.ConstrainedSEIRControl

namespace DomainsTest.Biology.Epidemiology.ConstrainedSEIRControl

/-- **Test parameters.** `η = 2/5`, `β_min = 1/4`, `β_nom = 1/2`, `γ_nom = 1/10`,
`γ_max = 1/3` and `I_max = 3/20`.
Source: Esterhuizen, Sauerteig, Streif and Worthmann (2024), arXiv:2403.09151v2, Section 2.1
(the parameters of the constrained SEIR model). -/
noncomputable def p0 : Params where
  eta := 2 / 5
  betaMin := 1 / 4
  betaNom := 1 / 2
  gammaNom := 1 / 10
  gammaMax := 1 / 3
  iMax := 3 / 20

/-- **The test parameters are valid.** `p0` satisfies `0 < η`, `0 < β_min < β_nom`,
`0 < γ_nom < γ_max` and `0 < I_max ≤ 1`.
Source: Esterhuizen, Sauerteig, Streif and Worthmann (2024), arXiv:2403.09151v2, Section 2.1
(the standing hypotheses on the parameters). -/
theorem p0_valid : p0.Valid := by
  constructor <;> norm_num [p0]

/-! ### Parameters -/

example : ¬ ({ p0 with betaMin := 1 / 2 } : Params).Valid := fun h => by
  have := h.betaMin_lt; norm_num [p0] at this

example : ¬ ({ p0 with gammaMax := 1 / 20 } : Params).Valid := fun h => by
  have := h.gammaNom_lt; norm_num [p0] at this

example : ¬ ({ p0 with iMax := 2 } : Params).Valid := fun h => by
  have := h.iMax_le_one; norm_num at this

example : ¬ ({ p0 with eta := 0 } : Params).Valid := fun h => by
  have := h.eta_pos; norm_num at this

example : ¬ ({ p0 with betaMin := 0 } : Params).Valid := fun h => by
  have := h.betaMin_pos; norm_num at this

example : ¬ ({ p0 with gammaNom := 0 } : Params).Valid := fun h => by
  have := h.gammaNom_pos; norm_num at this

/-- `γ_nom < γ_max` is strict: equal removal bounds are invalid. -/
example : ¬ ({ p0 with gammaMax := 1 / 10 } : Params).Valid := fun h => by
  have := h.gammaNom_lt; norm_num [p0] at this

/-- `0 < I_max` is strict: a zero hospital capacity is invalid. -/
example : ¬ ({ p0 with iMax := 0 } : Params).Valid := fun h => by
  have := h.iMax_pos; norm_num at this

/-! ### Admissible inputs -/

example : IsAdmissible p0 (fun _ => 1 / 2) (fun _ => 1 / 10) :=
  ⟨measurable_const, measurable_const, fun _ => by norm_num [p0], fun _ => by norm_num [p0]⟩

/-- A switched input: strongest distancing up to time `1`, then nominal contact; strongest
quarantine throughout. -/
example : IsAdmissible p0 (fun t => if t ≤ 1 then 1 / 4 else 1 / 2) (fun _ => 1 / 3) := by
  refine ⟨Measurable.ite measurableSet_Iic measurable_const measurable_const, measurable_const,
    fun t => ?_, fun _ => by norm_num [p0]⟩
  split_ifs <;> norm_num [p0]

example : ¬ IsAdmissible p0 (fun _ => 1 / 5) (fun _ => 1 / 10) := fun h => by
  have := (h.beta_mem 0).1; norm_num [p0] at this

example : ¬ IsAdmissible p0 (fun _ => 1) (fun _ => 1 / 10) := fun h => by
  have := (h.beta_mem 0).2; norm_num [p0] at this

example : ¬ IsAdmissible p0 (fun _ => 1 / 2) (fun _ => 1 / 20) := fun h => by
  have := (h.gamma_mem 0).1; norm_num [p0] at this

example : ¬ IsAdmissible p0 (fun _ => 1 / 2) (fun _ => 1 / 2) := fun h => by
  have := (h.gamma_mem 0).2; norm_num [p0] at this

/-! ### Trajectories -/

private theorem integral_exp (a c t : ℝ) (ha : a ≠ 0) :
    ∫ s in (0 : ℝ)..t, c * exp (-a * s) = c / a * (1 - exp (-a * t)) := by
  have hd : ∀ x ∈ uIcc 0 t,
      HasDerivAt (fun s => -(c / a) * exp (-a * s)) (c * exp (-a * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun s => -a * s) (-a) x := by
      simpa using (hasDerivAt_id x).const_mul (-a)
    refine ((h1.exp).const_mul (-(c / a))).congr_deriv ?_
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun s => c * exp (-a * s)).intervalIntegrable _ _)]
  simp only [mul_zero, exp_zero]
  ring

/-- The disease-free state `(1/2, 0, 0)` is a trajectory under every input. -/
example (β γ : ℝ → ℝ) :
    IsSolution p0 β γ (fun _ => 1 / 2) (fun _ => 0) (fun _ => 0) := by
  refine ⟨continuousOn_const, continuousOn_const, continuousOn_const, ?_, ?_, ?_⟩ <;>
    intro t _ <;> simp

/-- Removal at rate `γ ≡ 2` with no susceptibles and no exposed: `I(t) = (1/10) e^{-2t}`. -/
example (β : ℝ → ℝ) :
    IsSolution p0 β (fun _ => 2) (fun _ => 0) (fun _ => 0) (fun t => 1 / 10 * exp (-2 * t)) := by
  refine ⟨continuousOn_const, continuousOn_const, by fun_prop, fun t _ => by simp,
    fun t _ => by simp, fun t _ => ?_⟩
  have : ∫ s in (0 : ℝ)..t, (p0.eta * 0 - 2 * (1 / 10 * exp (-2 * s))) =
      ∫ s in (0 : ℝ)..t, (-1 / 5) * exp (-2 * s) := by
    congr 1; funext s; ring
  rw [this, integral_exp 2 (-1 / 5) t two_ne_zero]
  simp only [mul_zero, exp_zero]
  ring

/-- Incubation at rate `η = 2/5` with no susceptibles and no removal:
`E(t) = (1/2) e^{-2t/5}` and `I(t) = (1/2) (1 - e^{-2t/5})`. -/
example (β : ℝ → ℝ) :
    IsSolution p0 β (fun _ => 0) (fun _ => 0) (fun t => 1 / 2 * exp (-(2 / 5) * t))
      (fun t => 1 / 2 * (1 - exp (-(2 / 5) * t))) := by
  refine ⟨continuousOn_const, by fun_prop, by fun_prop, fun t _ => by simp, fun t _ => ?_,
    fun t _ => ?_⟩
  · have : ∫ s in (0 : ℝ)..t, (β s * 0 * (1 / 2 * (1 - exp (-(2 / 5) * s))) -
        p0.eta * (1 / 2 * exp (-(2 / 5) * s))) =
        ∫ s in (0 : ℝ)..t, (-1 / 5) * exp (-(2 / 5) * s) := by
      congr 1; funext s; simp only [p0]; ring
    rw [this, integral_exp (2 / 5) (-1 / 5) t (by norm_num)]
    simp only [mul_zero, exp_zero]
    ring
  · have : ∫ s in (0 : ℝ)..t, (p0.eta * (1 / 2 * exp (-(2 / 5) * s)) -
        0 * (1 / 2 * (1 - exp (-(2 / 5) * s)))) =
        ∫ s in (0 : ℝ)..t, (1 / 5) * exp (-(2 / 5) * s) := by
      congr 1; funext s; simp only [p0]; ring
    rw [this, integral_exp (2 / 5) (1 / 5) t (by norm_num)]
    simp only [mul_zero, exp_zero]
    ring

/-- Infection at contact rate `β ≡ 3` with constant `I = 1/2` (parameters with `η = 0`, no
removal): `S(t) = (1/2) e^{-3t/2}` and `E(t) = (1/2) (1 - e^{-3t/2})`. -/
example :
    IsSolution { p0 with eta := 0 } (fun _ => 3) (fun _ => 0)
      (fun t => 1 / 2 * exp (-(3 / 2) * t)) (fun t => 1 / 2 * (1 - exp (-(3 / 2) * t)))
      (fun _ => 1 / 2) := by
  refine ⟨by fun_prop, by fun_prop, continuousOn_const, fun t _ => ?_, fun t _ => ?_,
    fun t _ => by simp⟩
  · have : ∫ s in (0 : ℝ)..t, -(3 * (1 / 2 * exp (-(3 / 2) * s)) * (1 / 2)) =
        ∫ s in (0 : ℝ)..t, (-3 / 4) * exp (-(3 / 2) * s) := by
      congr 1; funext s; ring
    rw [this, integral_exp (3 / 2) (-3 / 4) t (by norm_num)]
    simp only [mul_zero, exp_zero]
    ring
  · have : ∫ s in (0 : ℝ)..t, (3 * (1 / 2 * exp (-(3 / 2) * s)) * (1 / 2) -
        (0 : ℝ) * (1 / 2 * (1 - exp (-(3 / 2) * s)))) =
        ∫ s in (0 : ℝ)..t, (3 / 4) * exp (-(3 / 2) * s) := by
      congr 1; funext s; ring
    simp only at this ⊢
    rw [this, integral_exp (3 / 2) (3 / 4) t (by norm_num)]
    simp only [mul_zero, exp_zero]
    ring

/-- A constant exposed class without inflow is not a trajectory: it must decay at rate `η`. -/
example (β γ : ℝ → ℝ) :
    ¬ IsSolution p0 β γ (fun _ => 0) (fun _ => 1 / 2) (fun _ => 0) := fun h => by
  have := h.E_eq 1 zero_le_one
  simp [p0] at this

/-- Constant `S = 1/2` and `I = 1/10` under `β ≡ 1/2` contradict the susceptible equation. -/
example (γ : ℝ → ℝ) :
    ¬ IsSolution p0 (fun _ => 1 / 2) γ (fun _ => 1 / 2) (fun _ => 0) (fun _ => 1 / 10) :=
  fun h => by
    have := h.S_eq 1 zero_le_one
    norm_num at this

/-- A constant infectious class under removal `γ ≡ 2` is not a trajectory. -/
example (β : ℝ → ℝ) :
    ¬ IsSolution p0 β (fun _ => 2) (fun _ => 0) (fun _ => 0) (fun _ => 1 / 10) := fun h => by
  have := h.I_eq 1 zero_le_one
  norm_num at this

/-! ### The state set, the box and the disease-free sets -/

example : ((1 / 10 : ℝ), (1 / 20 : ℝ), (1 / 10 : ℝ)) ∈ stateSet p0 := by
  norm_num [stateSet, p0]

example : ((1 / 10 : ℝ), (1 / 20 : ℝ), (1 / 5 : ℝ)) ∉ stateSet p0 := by
  norm_num [stateSet, p0]

example : ((1 / 2 : ℝ), (1 / 2 : ℝ), (1 / 20 : ℝ)) ∉ stateSet p0 := by
  norm_num [stateSet, p0]

example : ((-1 / 10 : ℝ), (0 : ℝ), (0 : ℝ)) ∉ stateSet p0 := by
  norm_num [stateSet, p0]

example : ((1 / 10 : ℝ), (-1 / 20 : ℝ), (1 / 10 : ℝ)) ∉ stateSet p0 := by
  norm_num [stateSet, p0]

example : ((1 / 10 : ℝ), (1 / 20 : ℝ), (-1 / 10 : ℝ)) ∉ stateSet p0 := by
  norm_num [stateSet, p0]

example : ((1 / 5 : ℝ), (3 / 80 : ℝ), (3 / 20 : ℝ)) ∈ box p0 := by
  norm_num [box, stateSet, p0]

example : ((1 / 4 : ℝ), (0 : ℝ), (0 : ℝ)) ∉ box p0 := by
  norm_num [box, stateSet, p0]

example : ((1 / 10 : ℝ), (1 / 20 : ℝ), (0 : ℝ)) ∈ stateSet p0 ∧
    ((1 / 10 : ℝ), (1 / 20 : ℝ), (0 : ℝ)) ∉ box p0 := by
  norm_num [box, stateSet, p0]

/-- `(0, 0, 1/5)` satisfies both bounds of the box but breaks the capacity constraint. -/
example : ((0 : ℝ), (0 : ℝ), (1 / 5 : ℝ)) ∉ box p0 := by
  norm_num [box, stateSet, p0]

example : ((1 / 2 : ℝ), (0 : ℝ), (0 : ℝ)) ∈ diseaseFree p0 := by
  norm_num [diseaseFree, stateSet, p0]

example : ((1 / 2 : ℝ), (0 : ℝ), (1 / 20 : ℝ)) ∉ diseaseFree p0 := by
  norm_num [diseaseFree, stateSet, p0]

example : ((1 / 2 : ℝ), (1 / 20 : ℝ), (0 : ℝ)) ∉ diseaseFree p0 := by
  norm_num [diseaseFree, stateSet, p0]

/-- A point with `E = I = 0` outside `𝕏` is not in `ℰ`. -/
example : ((2 : ℝ), (0 : ℝ), (0 : ℝ)) ∉ diseaseFree p0 := by
  norm_num [diseaseFree, stateSet, p0]

example : ((1 / 10 : ℝ), (0 : ℝ), (0 : ℝ)) ∈ diseaseFreeNom p0 := by
  norm_num [diseaseFreeNom, diseaseFree, stateSet, p0]

example : ((1 / 5 : ℝ), (0 : ℝ), (0 : ℝ)) ∈ diseaseFreeNom p0 := by
  norm_num [diseaseFreeNom, diseaseFree, stateSet, p0]

example : ((1 / 2 : ℝ), (0 : ℝ), (0 : ℝ)) ∉ diseaseFreeNom p0 := by
  norm_num [diseaseFreeNom, diseaseFree, stateSet, p0]

/-- A state of `𝕏` with `S ≤ γ_nom / β_nom` but `E > 0` is not in `ℰ_nom`. -/
example : ((1 / 10 : ℝ), (1 / 20 : ℝ), (0 : ℝ)) ∉ diseaseFreeNom p0 := by
  norm_num [diseaseFreeNom, diseaseFree, stateSet, p0]

/-! ### The admissible set and the trimmed admissible set -/

private theorem mem_admissibleSet_of_diseaseFree {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (s, (0 : ℝ), (0 : ℝ)) ∈ admissibleSet p0 := by
  have hX : (s, (0 : ℝ), (0 : ℝ)) ∈ stateSet p0 := by
    refine ⟨⟨hs0, hs1⟩, ?_, ?_, ?_, ?_⟩ <;> norm_num [p0]
    exact hs1
  refine ⟨hX, fun _ => 1 / 2, fun _ => 1 / 10, fun _ => s, fun _ => 0, fun _ => 0,
    ⟨measurable_const, measurable_const, fun _ => by norm_num [p0], fun _ => by norm_num [p0]⟩,
    ⟨continuousOn_const, continuousOn_const, continuousOn_const, fun t _ => by simp,
      fun t _ => by simp, fun t _ => by simp⟩, rfl, fun _ _ => hX⟩

example : ((1 / 2 : ℝ), (0 : ℝ), (0 : ℝ)) ∈ admissibleSet p0 :=
  mem_admissibleSet_of_diseaseFree (by norm_num) (by norm_num)

example : ((1 / 2 : ℝ), (0 : ℝ), (1 / 5 : ℝ)) ∉ admissibleSet p0 := fun h => by
  have := h.1
  norm_num [stateSet, p0] at this

/-- The state `(0, 1/2, 3/20)` lies in `𝕏` (at capacity) but not in `𝒜`: under every admissible
input the inflow `η E ≥ (1/5) e^{-2t/5}` beats the removal `γ I ≤ 1/20`, so `I(1) > I_max`. -/
example : ((0 : ℝ), (1 / 2 : ℝ), (3 / 20 : ℝ)) ∈ stateSet p0 ∧
    ((0 : ℝ), (1 / 2 : ℝ), (3 / 20 : ℝ)) ∉ admissibleSet p0 := by
  refine ⟨by norm_num [stateSet, p0], ?_⟩
  rintro ⟨-, β, γ, S, E, I, hu, h, h0, hX⟩
  simp only [Prod.mk.injEq] at h0
  obtain ⟨hS0, hE0, hI0⟩ := h0
  have hIle : ∀ r, 0 ≤ r → I r ≤ 3 / 20 := fun r hr => by
    have := (hX r hr).2.2.2.1; simpa [p0] using this
  have hInn : ∀ r, 0 ≤ r → 0 ≤ I r := fun r hr => (hX r hr).2.2.1.1
  have hElow : ∀ r, 0 ≤ r → 1 / 2 * exp (-(2 / 5) * r) ≤ E r := fun r hr => by
    have := (h.exposed_infected_ge p0_valid hu (by rw [hS0]) (by rw [hE0]; norm_num)
      (by rw [hI0]; norm_num) hr).1
    rw [hE0] at this
    simpa [p0] using this
  have hγ : IntegrableOn γ (Icc 0 1) :=
    Measure.integrableOn_of_bounded (M := 1 / 3) measure_Icc_lt_top.ne
      hu.measurable_gamma.aestronglyMeasurable (ae_of_all _ fun t => by
        have := hu.gamma_mem t
        rw [Real.norm_eq_abs, abs_of_nonneg (by norm_num [p0] at this ⊢; linarith [this.1])]
        simpa [p0] using this.2)
  have hcE : ContinuousOn E (Icc 0 1) := h.continuousOn_E.mono Icc_subset_Ici_self
  have hcI : ContinuousOn I (Icc 0 1) := h.continuousOn_I.mono Icc_subset_Ici_self
  have hint : IntervalIntegrable (fun s => p0.eta * E s - γ s * I s) volume 0 1 := by
    have h1 : IntegrableOn (fun s => p0.eta * E s) (Icc 0 1) :=
      (hcE.const_smul p0.eta).integrableOn_Icc
    have h2 : IntegrableOn (fun s => γ s * I s) (Icc 0 1) :=
      hγ.mul_continuousOn hcI isCompact_Icc
    exact ((h1.sub h2).mono_set (uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩
      ⟨zero_le_one, le_rfl⟩)).intervalIntegrable
  have hmono : ∫ s in (0 : ℝ)..1, ((1 / 5) * exp (-(2 / 5) * s) - 1 / 20) ≤
      ∫ s in (0 : ℝ)..1, (p0.eta * E s - γ s * I s) := by
    have hc : Continuous fun s : ℝ => (1 / 5) * exp (-(2 / 5) * s) - 1 / 20 := by fun_prop
    refine intervalIntegral.integral_mono_on zero_le_one (hc.intervalIntegrable _ _) hint
      fun r hr => ?_
    have h1 := hElow r hr.1
    have h2 : γ r * I r ≤ 1 / 3 * (3 / 20) := by
      have hg := hu.gamma_mem r
      simp only [p0, mem_Icc] at hg
      exact mul_le_mul hg.2 (hIle r hr.1) (hInn r hr.1) (by norm_num)
    simp only [p0]
    linarith
  have hval : ∫ s in (0 : ℝ)..1, ((1 / 5) * exp (-(2 / 5) * s) - 1 / 20) =
      1 / 2 * (1 - exp (-(2 / 5))) - 1 / 20 := by
    rw [intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun s : ℝ => (1 / 5) * exp (-(2 / 5) * s)).intervalIntegrable _ _)
      intervalIntegrable_const, integral_exp (2 / 5) (1 / 5) 1 (by norm_num),
      intervalIntegral.integral_const, smul_eq_mul]
    simp only [mul_one, sub_zero]
    ring
  have hexp : exp (-(2 / 5) : ℝ) ≤ 5 / 7 := by
    have h1 := Real.add_one_le_exp (2 / 5 : ℝ)
    rw [Real.exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
    linarith
  have hI1 := h.I_eq 1 zero_le_one
  rw [hI0] at hI1
  have := hIle 1 zero_le_one
  linarith

example : ((1 / 5 : ℝ), (0 : ℝ), (1 / 10 : ℝ)) ∈ trimmedAdmissibleSet p0 (1 / 20) := by
  have hA : ((1 / 5 : ℝ), (0 : ℝ), (1 / 10 : ℝ)) ∈ admissibleSet p0 :=
    box_subset_admissibleSet p0_valid (by norm_num [box, stateSet, p0])
  refine ⟨hA, fun h => ?_⟩
  have := h.2.2
  norm_num at this

example : ((1 / 5 : ℝ), (0 : ℝ), (1 / 10 : ℝ)) ∉ trimmedAdmissibleSet p0 (1 / 10) := by
  have hA : ((1 / 5 : ℝ), (0 : ℝ), (1 / 10 : ℝ)) ∈ admissibleSet p0 :=
    box_subset_admissibleSet p0_valid (by norm_num [box, stateSet, p0])
  rintro ⟨-, h⟩
  exact h ⟨hA, by norm_num [p0], by norm_num⟩

example : ((1 / 10 : ℝ), (0 : ℝ), (0 : ℝ)) ∈ trimmedAdmissibleSet p0 1 := by
  refine ⟨mem_admissibleSet_of_diseaseFree (by norm_num) (by norm_num), fun h => ?_⟩
  have := h.2.1
  norm_num [p0] at this

example : ((1 / 2 : ℝ), (0 : ℝ), (0 : ℝ)) ∉ trimmedAdmissibleSet p0 (1 / 10) := by
  rintro ⟨-, h⟩
  exact h ⟨mem_admissibleSet_of_diseaseFree (by norm_num) (by norm_num), by norm_num [p0],
    by norm_num⟩

/-- `(0, 0, 1/5)` is outside the removed layer (`S < γ_nom / β_nom`) but not in `𝒜`, since it
breaks the capacity constraint, so it is not in `𝒜'`. -/
example : ((0 : ℝ), (0 : ℝ), (1 / 5 : ℝ)) ∉ trimmedAdmissibleSet p0 (1 / 10) := by
  rintro ⟨h, -⟩
  have := h.1
  norm_num [stateSet, p0] at this

/-! ### Stage cost -/

example : stageCost p0 (1 / 3) ((1 / 2 : ℝ), (1 / 4 : ℝ), (1 / 10 : ℝ)) ((1 / 4 : ℝ), (1 / 3 : ℝ)) =
    1103 / 10800 := by
  norm_num [stageCost, p0]

example : stageCost p0 1 ((1 / 2 : ℝ), (1 / 4 : ℝ), (1 / 10 : ℝ)) ((1 / 4 : ℝ), (1 / 3 : ℝ)) =
    29 / 400 := by
  norm_num [stageCost, p0]

example : stageCost p0 0 ((1 / 2 : ℝ), (1 / 4 : ℝ), (1 / 10 : ℝ)) ((1 / 2 : ℝ), (1 / 10 : ℝ)) =
    0 := by
  norm_num [stageCost, p0]

end DomainsTest.Biology.Epidemiology.ConstrainedSEIRControl
