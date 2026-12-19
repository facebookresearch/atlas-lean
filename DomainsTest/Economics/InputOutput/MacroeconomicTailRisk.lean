/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.InputOutput.MacroeconomicTailRisk
import Mathlib.Tactic

/-!
# Tests for the macroeconomic tail-risk definitions

* `gaussianEconomy`: a one-sector economy with standard normal shocks satisfies every assumption of
  the structure, so the definitions are not vacuous.
* With no intermediate goods (`μ = 0`), every normalization constant `ζᵢ` is `1`.
* When goods markets clear, value added equals the value `∑ᵢ pᵢ cᵢ` of final consumption.
* The tail ratio of a constant `0` output is `+∞`: its standard deviation is `0` and it never
  falls below `0`.
-/

namespace DomainsTest.Economics.InputOutput.MacroeconomicTailRisk

open Domains.Economics.InputOutput.MacroeconomicTailRisk MeasureTheory ProbabilityTheory

/-- A one-sector economy with standard normal shocks and no intermediate goods. -/
noncomputable def gaussianEconomy : Economy (Fin 1) where
  μ := 0
  μ_nonneg := le_rfl
  μ_lt_one := zero_lt_one
  A := 1
  A_nonneg := fun i j => by fin_cases i; fin_cases j; simp
  rowSum_eq_one := fun i => by fin_cases i; simp [Matrix.one_apply]
  β := fun _ => 1
  β_pos := fun _ => one_pos
  sum_β := by simp
  F := gaussianReal 0 1
  isProbabilityMeasure_F := inferInstance
  map_neg_F := by
    have h := gaussianReal_map_neg (μ := 0) (v := 1)
    rw [neg_zero] at h
    exact h
  pos_Ioo := fun a b hab => by
    refine pos_iff_ne_zero.mpr fun h => ?_
    have h0 := gaussianReal_absolutelyContinuous' 0 one_ne_zero h
    rw [Real.volume_Ioo] at h0
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne' h0
  memLp_two := memLp_id_gaussianReal 2
  variance_eq_one := by rw [variance_id_gaussianReal]; rfl

/-- With no intermediate goods, every normalization constant is `1`. -/
theorem normalization_eq_one {ι : Type*} [Fintype ι] (E : Economy ι) (h : E.μ = 0) (i : ι) :
    E.normalization i = 1 := by
  simp [Economy.normalization, h]

/-- When goods markets clear, value added is the value of final consumption. -/
theorem valueAdded_eq_sum_mul {ι : Type*} [Fintype ι] (p c x : ι → ℝ) (X : Matrix ι ι ℝ)
    (hclear : ∀ i, c i + ∑ j, X j i = x i) :
    Economy.valueAdded p x X = ∑ i, p i * c i := by
  have hx : ∀ i, p i * x i = p i * c i + ∑ j, p i * X j i := fun i => by
    rw [← hclear i, mul_add, Finset.mul_sum]
  simp_rw [Economy.valueAdded, hx, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => p i * X j i)]
  ring

/-- The tail ratio of the constant output `0` is `+∞`. -/
theorem outputTailRatio_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (τ : ℝ) :
    outputTailRatio P (fun _ => (0 : ℝ)) τ = ⊤ := by
  have hv : variance (fun _ : Ω => (0 : ℝ)) P = 0 := variance_zero P
  simp [outputTailRatio, hv]

end DomainsTest.Economics.InputOutput.MacroeconomicTailRisk
