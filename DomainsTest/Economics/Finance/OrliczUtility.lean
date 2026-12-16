/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Finance.OrliczUtilityDual
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

open MeasureTheory OrliczUtility Filter
open scoped ENNReal NNReal Topology

private noncomputable def affineUtility : Utility where
  a := ⊥
  a_lt_zero := by simp
  u x := x
  monotone_u := fun _ _ h => EReal.coe_le_coe_iff.mpr h
  ne_top := EReal.coe_ne_top
  interior_finite := fun x _ => EReal.bot_lt_coe x
  below_domain := fun _ h => (not_lt_bot h).elim
  concave := by
    change ConcaveOn ℝ {x : ℝ | (⊥ : EReal) < (x : EReal)} (fun x => x)
    have h : {x : ℝ | (⊥ : EReal) < (x : EReal)} = Set.univ := by
      ext x
      simp
    rw [h]
    exact concaveOn_id convex_univ
  tendsto_bot := EReal.tendsto_coe_atBot

-- Case of affine utility from Example 4: the Young loss is exactly |x|.
example (x : ℝ) : lossYoung affineUtility x = ENNReal.ofReal |x| := by
  simp [lossYoung, affineUtility]

-- A utility loss equal to −∞ on a set of full probability stays −∞.
example : extendedExpectation (Measure.dirac (0 : ℝ)) (fun _ => ⊥) = ⊥ := by
  simp [extendedExpectation]

private def trivialGain (_ : ℝ≥0 → ℝ → Fin 1 → ℝ) (G : ℝ≥0 → ℝ → ℝ) : Prop := G = 0

private def F : Filtration ℝ≥0 (inferInstance : MeasurableSpace ℝ) :=
  Filtration.const ℝ≥0 ⊥ bot_le

-- A constant price makes the stochastic gain zero for the unit integrand as well as for cash.
example : IsSuitableLoss (P := Measure.dirac (0 : ℝ)) F 1
    (fun (_ : Fin 1) (_ : ℝ≥0 → ℝ → ℝ) G => G = 0) 1 := by
  refine ⟨le_rfl, fun _ => ⟨1, 0, stronglyMeasurable_const, rfl, ?_, ?_⟩⟩
  · simp
  · filter_upwards [AEEqFun.coeFn_one (μ := Measure.dirac (0 : ℝ)) (β := ℝ)] with ω hω
    simp [hω]

-- Zero is attainable under the W-loss bound, and a negative W does not qualify.
example : (0 : ℝ →ₘ[Measure.dirac (0 : ℝ)] ℝ) ∈ lossBoundedTerminalGains F 1 trivialGain 0 := by
  refine ⟨0, 0, stronglyMeasurable_const, le_rfl, rfl, ⟨1, zero_lt_one, ?_⟩, ?_⟩
  · filter_upwards [AEEqFun.coeFn_zero (μ := Measure.dirac (0 : ℝ)) (β := ℝ)] with ω hω
    simp [hω]
  · exact (AEEqFun.coeFn_zero (μ := Measure.dirac (0 : ℝ)) (β := ℝ)).symm

example (W : ℝ →ₘ[Measure.dirac (0 : ℝ)] ℝ) (hW : ¬ 0 ≤ W) :
    lossBoundedTerminalGains F 1 trivialGain W = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro k ⟨_, _, _, hn, _⟩
  exact hW hn
