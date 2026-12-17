/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Physics.RelaxationTimeDrift
import Mathlib.Tactic.NormNum
import MathlibExt.Probability.Distributions.ExponentialMoments

/-! # Scalar drift and current for negatively charged carriers -/

open MeasureTheory ProbabilityTheory WantedExt.Physics
open scoped NNReal

-- With mass 2 and mean flight time 3, a force of −8 gives drift −12. At density 5,
-- charges of −2 in a field of 4 therefore give a positive current of 120.
example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N M : ℝ≥0 → Ω → ℕ) (hN : IsPoissonProcess N (Real.toNNReal (1 / 3)) P)
    (hM : IsPoissonProcess M (Real.toNNReal (1 / 3)) P)
    (hNM : IndepFun (fun ω t ↦ N t ω) (fun ω t ↦ M t ω) P)
    (age : Ω → ℝ) (hm : AEMeasurable age P)
    (ha : ∀ t : ℝ≥0, ∀ᵐ ω ∂P, (t : ℝ) < age ω ↔ N t ω = 0)
    (V : Ω → Fin 1 → ℝ) (hV : Integrable V P) (hV0 : ∫ ω, V ω ∂P = 0)
    (hind : IndepFun V (fun ω ↦ ((fun t ↦ N t ω), (fun t ↦ M t ω))) P) :
    let drift (F : Fin 1 → ℝ) := ∫ ω, V ω + (age ω / 2) • F ∂P
    P.real {ω | age ω ≤ 3} = 1 - Real.exp (-1) ∧ (∫ ω, age ω ∂P) = 3 ∧ drift 0 = 0 ∧
      drift (fun _ ↦ -8) 0 = -12 ∧ -10 * drift (fun _ ↦ -8) 0 = 120 := by
  intro drift
  obtain ⟨hLaw, _, hmean, hforce, hzero, hcurrent⟩ :=
    relaxation_time_drift_mobility_conductivity P (m := 2) (τ := 3) (n := 5) (q := -2)
      (by norm_num) (by norm_num) (by norm_num) N M hN (hFuture := hM) (hPastFuture := hNM)
      age hm ha (fun _ ↦ V) (fun _ ↦ hV) (fun _ ↦ hV0) (hMeanSpeed := ⟨_, fun _ ↦ le_rfl⟩)
      (hVelocityTimes := hind.comp (Measurable.of_eval fun _ : ℤ ↦ measurable_id) measurable_id)
  refine ⟨?_, hmean, hzero, ?_, ?_⟩
  · rw [measureReal_le_of_hasLaw_expMeasure (by norm_num) hLaw (by norm_num)]
    norm_num
  · have h := ((hforce (fun _ ↦ -8)).2.2.2.2 0).1
    norm_num at h
    exact h
  · have fieldForce : (-2 : ℝ) • (fun _ : Fin 1 ↦ (4 : ℝ)) = (fun _ ↦ -8) := by
      funext i
      norm_num [Pi.smul_apply, smul_eq_mul]
    have h := hcurrent (fun _ ↦ 4)
    dsimp only at h
    rw [fieldForce] at h
    have h0 := congrFun h 0
    norm_num [Pi.smul_apply, smul_eq_mul] at h0 ⊢
    exact h0
