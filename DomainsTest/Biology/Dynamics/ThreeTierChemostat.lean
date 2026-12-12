/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Dynamics.ThreeTierChemostat
import Mathlib.Tactic.NormNum

/-! Tests for the three-tiered chemostat food web. For Monod growth with `m₀ = 2` and all other
constants `1`, the model is concrete: growth rates are computed, the washout state is a zero of the
vector field, `M₂` inverts `μ₂`, the window of hydrogen concentrations for `D = 1/5` contains the
break-even concentration `M₂(D) = 1/4`, so `D ∈ I₂`, and the explicit point `ss3Point` is a zero of
the vector field. The nominal yields of the source give `ω ≈ 0.53`. -/

@[expose] public section

namespace DomainsTest.Biology.Dynamics.ThreeTierChemostat

open Domains.Biology.Dynamics.ThreeTierChemostat
open Domains.Biology.Dynamics.ThreeTierChemostat.Monod
open MathlibExt.Biology.Dynamics.MichaelisMenten (mmRate mmRate_lt tendsto_mmRate)
open Set

/-- Monod growth with `m₀ = 2` and every other constant `1`. -/
noncomputable def kin : Kinetics :=
  monodKinetics 2 1 1 1 1 1 1 1 (by norm_num) one_pos one_pos one_pos one_pos one_pos one_pos
    one_pos

/-- The nominal yields `Y₀ = 0.019`, `Y₁ = 0.04` of the source give `ω ≈ 0.53`. -/
example : (0.53 : ℝ) < omega (19 / 1000) (4 / 100) ∧ omega (19 / 1000) (4 / 100) < 0.54 := by
  unfold omega
  constructor <;> norm_num [lt_div_iff₀, div_lt_iff₀]

/-- The growth rates of the example, at `(s₀, s₂) = (1, 1)`: `μ₀ = 2 · 1/2 · 1/2 = 1/2`. -/
example : kin.μ₀ 1 1 = 1 / 2 := by
  simp only [kin, monodKinetics, mmRate]
  norm_num

/-- `μ₁(1, 1) = 1/2 · 1/(1 + 1) = 1/4`. -/
example : kin.μ₁ 1 1 = 1 / 4 := by
  simp only [kin, monodKinetics, mmRate, inhibition]
  norm_num

/-- `μ₂(1/4) = 1/5`. -/
theorem μ₂_quarter : kin.μ₂ (1 / 4) = 1 / 5 := by
  simp only [kin, monodKinetics, mmRate]
  norm_num

/-- The washout state is a steady state of the example system, for any parameters. -/
example (ω D a₀ a₁ a₂ s : ℝ) (hs : 0 ≤ s) :
    IsSteadyState kin ω D a₀ a₁ a₂ s (washout s) :=
  washout_isSteadyState kin ω D a₀ a₁ a₂ hs

/-- At the washout state the vector field vanishes, component by component, whatever `s`. -/
example (ω D a₀ a₁ a₂ s : ℝ) : vectorField kin ω D a₀ a₁ a₂ s (washout s) = 0 := by
  ext i
  fin_cases i <;> simp [vectorField, washout]

/-- Lemma 1: `M₂` inverts `μ₂`, so `M₂(1/5) = 1/4`. -/
theorem M₂_fifth : M₂ kin (1 / 5) = 1 / 4 := by
  rw [← μ₂_quarter]
  exact M₂_μ₂ kin (by norm_num)

/-- The hydrogenotroph's upper growth bound is `μ₂(+∞) = 1`. -/
example : supGrowth kin.μ₂ = ((1 : ℝ) : EReal) := by
  have := supGrowth_mul (A := mmRate 1 1) (m := 1) (c := 1) zero_le_one
    (fun s hs ↦ (mmRate_lt one_pos one_pos hs).le) (tendsto_mmRate 1 1)
  simpa [kin, monodKinetics] using this

/-- `s₂ = 1/4` lies in the window of hydrogen concentrations for `D = 1/5`: `μ₀(+∞, 1/4) = 2/5`
and `μ₁(+∞, 1/4) = 4/5` both exceed `D`. -/
theorem quarter_mem_window : (1 / 4 : ℝ) ∈ window kin 0 0 (1 / 5) := by
  have h₀ := supGrowth_mul (A := mmRate 2 1) (m := 2) (c := mmRate 1 1 (1 / 4))
    (by unfold mmRate; norm_num) (fun s hs ↦ (mmRate_lt two_pos one_pos hs).le)
    (tendsto_mmRate 2 1)
  have h₁ := supGrowth_mul (A := mmRate 1 1) (m := 1) (c := inhibition 1 (1 / 4))
    (inhibition_pos one_pos (by norm_num)).le
    (fun s hs ↦ (mmRate_lt one_pos one_pos hs).le) (tendsto_mmRate 1 1)
  refine ⟨by norm_num, ?_, ?_⟩
  · simp only [kin, monodKinetics]
    rw [h₀]
    refine EReal.coe_lt_coe_iff.mpr ?_
    unfold mmRate
    norm_num
  · simp only [kin, monodKinetics]
    rw [h₁]
    refine EReal.coe_lt_coe_iff.mpr ?_
    unfold inhibition
    norm_num

/-- For `D = 1/5` and no maintenance, `D ∈ I₂`: the break-even concentration `M₂(D) = 1/4`
exists and lies in the window. -/
theorem fifth_mem_I₂ : (1 / 5 : ℝ) ∈ I₂ kin 0 0 0 := by
  have hsup : supGrowth kin.μ₂ = ((1 : ℝ) : EReal) := by
    have := supGrowth_mul (A := mmRate 1 1) (m := 1) (c := 1) zero_le_one
      (fun s hs ↦ (mmRate_lt one_pos one_pos hs).le) (tendsto_mmRate 1 1)
    simpa [kin, monodKinetics] using this
  refine ⟨⟨by norm_num, ⟨1 / 4, quarter_mem_window⟩⟩, ?_, ?_⟩
  · rw [hsup]
    exact EReal.coe_lt_coe_iff.mpr (by norm_num)
  · rw [add_zero, M₂_fifth]
    exact quarter_mem_window

/-- The explicit `SS₃` point of the example (any `ω`, any inflow) is a zero of its vector field. -/
example (ω s₀in : ℝ) :
    vectorField kin ω (1 / 5) 0 0 0 s₀in (ss3Point kin ω (1 / 5) 0 0 0 s₀in) = 0 :=
  vectorField_ss3Point kin fifth_mem_I₂ (by norm_num) (by norm_num) (by norm_num)

/-- The `SS₃` point's hydrogen component is the break-even concentration `M₂(D) = 1/4`. -/
example (ω s₀in : ℝ) : ss3Point kin ω (1 / 5) 0 0 0 s₀in 5 = 1 / 4 := by
  rw [ss3Point_five, add_zero, M₂_fifth]

/-- The explicit `SS₂` point at `s₂ = 1/4` and the inflow `s₀ⁱⁿ = ψ(1/4, D)` is a zero of the
vector field, for every `ω ≠ 1`: the hypotheses of `vectorField_ss2Point` are satisfiable. -/
example (ω : ℝ) (hω : ω ≠ 1) :
    vectorField kin ω (1 / 5) 0 0 0 (psi kin ω 0 0 (1 / 5) (1 / 4))
      (ss2Point kin (1 / 5) 0 0 (psi kin ω 0 0 (1 / 5) (1 / 4)) (1 / 4)) = 0 :=
  vectorField_ss2Point kin (by norm_num) (by norm_num) hω quarter_mem_window rfl

end DomainsTest.Biology.Dynamics.ThreeTierChemostat
