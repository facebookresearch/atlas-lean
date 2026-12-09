/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.PDE.EllipticOptimalControl
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Active box constraints for a zero control coefficient -/

open MeasureTheory Set
open scoped ENNReal
open MathlibExt.Analysis.PDE.EllipticOptimalControl
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)

section

variable {U : Set (E 1)} [IsFiniteMeasure (volume.restrict U)]

local notation "μU" => volume.restrict U
local notation "V" => Lp ℝ 2 μU

private theorem const_le_const {a b : ℝ} (h : a ≤ b) :
    Lp.const 2 μU a ≤ (Lp.const 2 μU b : V) := by
  apply (Lp.coeFn_le _ _).1
  filter_upwards [Lp.coeFn_const 2 μU a, Lp.coeFn_const 2 μU b] with x ha hb
  simpa only [ha, hb, Function.const_apply] using h

private theorem minOn_zeroCoefficient (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (desired : V) {a b : ℝ} (hab : a ≤ b) {c : ℝ} (hc : c = min b (max a 0)) :
    IsMinOn (trackingCost (by decide : 0 < 1) hU hb (0 : Lp ℝ ⊤ μU) desired 1)
      (Icc (Lp.const 2 μU a) (Lp.const 2 μU b)) (Lp.const 2 μU c) := by
  have h₁ : a ≤ c := hc.symm ▸ le_min hab (le_max_left _ _)
  have h₂ : c ≤ b := hc.symm ▸ min_le_left _ _
  have h := elliptic_optimality_system (by decide : 0 < 1) hU hb (0 : Lp ℝ ⊤ μU) desired
    (Lp.const 2 μU a) (Lp.const 2 μU b) (const_le_const hab) (by norm_num : (0 : ℝ) < 1)
  apply (h.2.2.1 _ ⟨const_le_const h₁, const_le_const h₂⟩).2
  filter_upwards [Lp.coeFn_const 2 μU c, Lp.coeFn_const 2 μU a, Lp.coeFn_const 2 μU b,
    Lp.coeFn_zero ℝ ⊤ μU] with x hxc hxa hxb hxzero
  simpa only [hxc, hxa, hxb, hxzero, Function.const_apply, Pi.zero_apply, zero_mul, zero_div]
    using hc

/-- A positive admissible interval makes the lower bound active when the state ignores control. -/
example (hU : IsOpen U) (hb : Bornology.IsBounded U) (desired : V) :
    IsMinOn (trackingCost (by decide : 0 < 1) hU hb (0 : Lp ℝ ⊤ μU) desired 1)
      (Icc (Lp.const 2 μU 1) (Lp.const 2 μU 2)) (Lp.const 2 μU 1) :=
  minOn_zeroCoefficient hU hb desired (by norm_num) (by norm_num)

/-- A negative admissible interval instead makes the upper bound active. -/
example (hU : IsOpen U) (hb : Bornology.IsBounded U) (desired : V) :
    IsMinOn (trackingCost (by decide : 0 < 1) hU hb (0 : Lp ℝ ⊤ μU) desired 1)
      (Icc (Lp.const 2 μU (-2)) (Lp.const 2 μU (-1))) (Lp.const 2 μU (-1)) :=
  minOn_zeroCoefficient hU hb desired (by norm_num) (by norm_num)

omit [IsFiniteMeasure (volume.restrict U)] in
/-- Increasing the penalty from one to two changes the cost by half the control's squared norm. -/
example (hU : IsOpen U) (hb : Bornology.IsBounded U) (β : Lp ℝ ⊤ μU) (desired u : V) :
    trackingCost (by decide : 0 < 1) hU hb β desired 2 u -
      trackingCost (by decide : 0 < 1) hU hb β desired 1 u = ‖u‖ ^ 2 / 2 := by
  simp only [trackingCost_apply]
  ring

end

section NonzeroCoefficient

open MathlibExt.Analysis.PDE.EllipticRegularityWanted
open scoped RealInnerProductSpace

local notation "U₁" => Metric.ball (0 : E 1) 1
local notation "μ₁" => volume.restrict U₁
local notation "L₂" => Lp ℝ 2 μ₁
local notation "h₁" => (by decide : 0 < 1)
local notation "hopen" => (Metric.isOpen_ball : IsOpen U₁)
local notation "hbounded" => (Metric.isBounded_ball : Bornology.IsBounded U₁)
local notation "P₁" => poissonSolutionOperator h₁ hopen hbounded

local instance : IsFiniteMeasure μ₁ :=
  isFiniteMeasure_restrict.mpr (measure_ball_lt_top.ne : volume U₁ ≠ ∞)

private noncomputable def unitLoad : L₂ := Lp.const 2 μ₁ 1

private theorem unitLoad_ne_zero : unitLoad ≠ 0 := by
  intro h
  have hOne : (unitLoad : E 1 → ℝ) =ᵐ[μ₁] fun _ => 1 := Lp.coeFn_const 2 μ₁ 1
  have hZero : (unitLoad : E 1 → ℝ) =ᵐ[μ₁] fun _ => 0 := by
    rw [h]
    exact Lp.coeFn_zero ℝ 2 μ₁
  have hf : ∀ᵐ x ∂μ₁, False := (hOne.symm.trans hZero).mono fun _ hx => one_ne_zero hx
  have hz : volume U₁ = 0 := by simpa [ae_iff] using hf
  exact (Metric.measure_ball_pos volume (0 : E 1) zero_lt_one).ne' hz

/-- On the open unit ball in dimension one, the nonzero constant load gives a weak Dirichlet
solution. Reciprocity compares its response with the response to the constant load two. -/
example : unitLoad ≠ 0 ∧ MemH10On U₁ (P₁ unitLoad) ∧
    IsWeakSolutionOn U₁ laplacianCoeff 0 0 unitLoad (P₁ unitLoad) ∧
    ⟪P₁ unitLoad, (Lp.const 2 μ₁ 2 : L₂)⟫ = ⟪unitLoad, P₁ (Lp.const 2 μ₁ 2)⟫ := by
  have h := poissonSolutionOperator_spec h₁ hopen hbounded unitLoad
  exact ⟨unitLoad_ne_zero, h.1, h.2,
    poissonSolutionOperator_inner h₁ hopen hbounded unitLoad (Lp.const 2 μ₁ 2)⟩

/-- At coefficient one the control is the load. Choosing the desired state to be the realized
state plus that load makes the adjoint use the same load, rather than its negative. -/
example :
    let β := Lp.const ⊤ μ₁ (1 : ℝ)
    controlToState h₁ hopen hbounded β unitLoad = P₁ unitLoad ∧
      adjointState h₁ hopen hbounded β (P₁ unitLoad + unitLoad) unitLoad = P₁ unitLoad := by
  intro β
  have hβ : (β : E 1 → ℝ) =ᵐ[μ₁] fun _ => 1 := Lp.coeFn_const ⊤ μ₁ 1
  have h := controlToState_apply_of_ae_eq_one h₁ hopen hbounded β hβ unitLoad
  refine ⟨h, ?_⟩
  rw [adjointState_apply, h, add_sub_cancel_left]

end NonzeroCoefficient
