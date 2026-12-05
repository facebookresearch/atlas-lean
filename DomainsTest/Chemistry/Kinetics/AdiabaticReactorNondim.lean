/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Chemistry.Kinetics.AdiabaticReactorNondim

/-!
# Adiabatic reactor scaling checks

With `D = 2`, `Cin = 4`, `Tin = 3`, `b = β = 2`, the half-converted state is `(C,T) = (2,6)`.
The dimensional Arrhenius rate there is exactly `2`, although its value at the feed is `2/e`.
These checks compute the balances and residual separately, and reject a wrong temperature at
the correct conversion. A zero-enthalpy case checks time scaling on a nonconstant trajectory.
-/

@[expose] public section

namespace Domains.Chemistry.Kinetics.AdiabaticReactorNondim

open Chemistry.ReactingTransportPorts Chemistry.AdiabaticReactor

private noncomputable def tank : Parameters where
  Q := 6
  V := 3
  Cin := 4
  Tin := 3
  k₀ := 2 * Real.exp 1
  Ea := 12
  R := 2
  ρCp := 2
  ΔH := -3
  Q_pos := by norm_num
  V_pos := by norm_num
  Cin_pos := by norm_num
  Tin_pos := by norm_num
  k₀_pos := mul_pos (by norm_num) (Real.exp_pos _)
  Ea_pos := by norm_num
  R_pos := by norm_num
  ρCp_pos := by norm_num
  ΔH_nonpos := by norm_num

private lemma scales : tank.D = 2 ∧ tank.a = 1 ∧ tank.b = 2 ∧ tank.β = 2 := by
  norm_num [Parameters.a, Parameters.D, Parameters.b, Parameters.β, tank, Real.log_exp]

example : tank.Da = Real.exp (-1) := by
  rw [show tank.Da = _ from scaled_rate tank tank.Tin]
  norm_num [tank.Tin_pos.ne', scales.2.1, scales.2.2.1]

private lemma dimensional_check : tank.field 2 6 = 0 := by
  have hk : arrheniusRateConstant tank.k₀ (tank.Ea / tank.R) 6 = 2 := by
    norm_num [arrheniusRateConstant, tank, Real.exp_neg, mul_assoc, (Real.exp_pos _).ne']
  rw [Parameters.field, cstrField, hk, scales.1]
  norm_num [concentrationRhs, temperatureRhs, tank, Prod.ext_iff]

private lemma scalar_check : conversionResidual tank (1 / 2) = 0 := by
  norm_num [conversionResidual, scales.2.1, scales.2.2.1, scales.2.2.2, Real.exp_zero]

-- Both balances and the scaled residual were evaluated independently above.
example : tank.field 2 6 = 0 ∧ conversionResidual tank (1 / 2) = 0 ∧
    (6 : ℝ) = tank.Tin + (tank.Tin * tank.β) * (1 / 2) := by
  exact ⟨dimensional_check, scalar_check, by rw [scales.2.2.2]; norm_num [tank]⟩

example : tank.field 2 6 = 0 ↔ IsSteadyState 1 2 2 (1 / 2, 2) := by
  have h := equilibrium_iff tank 2 6
  rw [scales.2.1, scales.2.2.1, scales.2.2.2] at h
  convert h using 2
  norm_num [tank]

-- At the hand-computed steady state the combined theorem preserves physical temperature and
-- admissible initial concentration as well as the steady balances.
example : (0 < (2 : ℝ) ∧ IsSteadyState 1 2 2 (1 / 2, 2)) ∧
    ((1 / 2 : ℝ) ∈ Set.Icc 0 1 ∧ 0 < (2 : ℝ)) := by
  obtain ⟨_, heq, hini⟩ := nondimensionalization_correspondences tank (fun _ ↦ 2) (fun _ ↦ 6)
    (Set.Icc 0 1)
  have h := (heq 2 6).mp ⟨by norm_num, dimensional_check⟩
  rw [scales.2.1, scales.2.2.1, scales.2.2.2] at h
  constructor
  · norm_num [tank] at h ⊢
    exact h
  · have hi := hini.mp ⟨by norm_num [tank, Set.mem_Icc], by norm_num⟩
    convert hi using 1 <;> norm_num [tank]

-- Keeping conversion fixed but changing the temperature breaks the energy balance.
example : tank.field 2 5 ≠ 0 := by
  intro h
  have ht := ((equilibrium_iff_conversion tank 2 5).mp h).1
  rw [scales.2.2.2] at ht
  norm_num [tank] at ht

-- Removing enthalpy release and taking Ea/(R Tin) = 1 makes k(Tin) = D = 2.
private noncomputable def neutral : Parameters :=
  { tank with Ea := 6, Ea_pos := by norm_num, ΔH := 0, ΔH_nonpos := le_rfl }

example : ∃! x : ℝ, conversionResidual neutral x = 0 := by
  apply unique_conversion_of_small_heat_feedback
  norm_num [Parameters.β, neutral, tank]

private noncomputable def pathC (t : ℝ) : ℝ := 2 + 2 * Real.exp (-(4 * t))

private lemma neutral_field (t : ℝ) :
    neutral.field (pathC t) 3 = (-8 * Real.exp (-(4 * t)), 0) := by
  have hk : arrheniusRateConstant neutral.k₀ (neutral.Ea / neutral.R) 3 = 2 := by
    norm_num [arrheniusRateConstant, neutral, tank, Real.exp_neg, mul_assoc, (Real.exp_pos _).ne']
  rw [Parameters.field, cstrField, hk]
  norm_num [concentrationRhs, temperatureRhs, Parameters.D, neutral, tank, pathC, Prod.ext_iff]
  ring

-- The nonconstant dimensional path on [0,1] gives c(τ) = C(τ/2)/4 on [0,2].
example : ∀ τ ∈ Set.Icc (0 : ℝ) 2, HasDerivWithinAt (fun s ↦ pathC (s / 2) / 4)
    (1 - pathC (τ / 2) / 4 - pathC (τ / 2) / 4) (Set.Icc 0 2) τ := by
  have hI : (fun t ↦ neutral.D * t) '' Set.Icc (0 : ℝ) 1 = Set.Icc 0 2 := by
    change (fun t ↦ (6 / 3 : ℝ) * t) '' _ = _
    norm_num
    ext τ
    constructor
    · rintro ⟨t, ⟨ht, ht'⟩, rfl⟩
      constructor <;> linarith
    · rintro ⟨hτ, hτ'⟩
      exact ⟨τ / 2, ⟨by linarith, by linarith⟩, by ring⟩
  have hscale := (nondimensionalization_correspondences neutral pathC (fun _ ↦ 3) (Set.Icc 0 1)).1
  have hs := hscale.mp (by
    intro t _
    rw [neutral_field]
    refine ⟨by norm_num, ?_, hasDerivWithinAt_const _ _ _⟩
    have hd := (((hasDerivAt_id' t).const_mul 4).neg.exp.const_mul 2).const_add 2
    apply hd.hasDerivWithinAt.congr_deriv
    simp only [Pi.neg_apply]
    ring)
  rw [hI] at hs
  intro τ hτ
  have hc := (hs τ hτ).2.1
  norm_num [Parameters.D, Parameters.a, Parameters.b, neutral, tank, Real.log_exp] at hc
  exact hc

end Domains.Chemistry.Kinetics.AdiabaticReactorNondim
