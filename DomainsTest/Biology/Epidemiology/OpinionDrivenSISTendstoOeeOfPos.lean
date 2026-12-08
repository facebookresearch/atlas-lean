/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.OpinionDrivenSISTendstoOeeOfPos
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Tests for bistable convergence to the risk-seeking equilibrium

For the concrete boundary instance `β̄ = 1`, `δ = 1 / 4`, `τ_x = 1`, `k_p = 2`,
`k_x = 0`, `u_0 = 0` (second threshold `β̄* = 1 / 2`), convergence and eventual
`ε`-closeness to `OEE⁺` are derived assuming the opinionated roots are exactly two
ordered values. Separate tests establish a root on each side of the indifferent
axis; they do not establish the exact-two-roots assumption.
-/

namespace DomainsTest.Biology.Epidemiology.OpinionDrivenSISTendstoOeeOfPos

open Set Filter Topology
open Domains.Biology.Epidemiology.OpinionDrivenSIS
open WantedExt.Biology.Epidemiology.OpinionDrivenSISWanted (tendsto_oee_of_pos)
open MathlibExt.Analysis.ODE (IsForwardSolution)

/-- Concrete parameters with `β̄* = 1 / 2`: `β̄ = 1`, `δ = 1 / 4`, `τ_x = 1`, `k_p = 2`,
`k_x = 0`, `u_0 = 0`. -/
private noncomputable def testParams : Params := ⟨1, 1 / 4, 1, 2, 0, 0⟩

/-- The second threshold of the concrete instance is `1 / 2`. -/
private theorem testParams_betaStar : testParams.betaStar = 1 / 2 := by
  simp only [testParams, Params.betaStar]
  norm_num

/-- Conditional convergence on the concrete instance, assuming exactly two ordered roots. -/
theorem tendsto_oee_concrete {xm xp : ℝ} (hle : xm ≤ xp)
    (hroots : testParams.opinionatedRoots = {xm, xp}) {z : ℝ → Fin 2 → ℝ}
    (hz : IsForwardSolution testParams.field z) (hp0 : z 0 0 ∈ Ioo 0 1)
    (hx0 : z 0 1 ∈ Ioo 0 1) : Tendsto z atTop (𝓝 (testParams.oee xp)) := by
  refine tendsto_oee_of_pos testParams (by norm_num [testParams]) (by norm_num [testParams])
    (by norm_num [testParams]) (by norm_num [testParams]) (by norm_num [testParams])
    (by norm_num [testParams]) (by norm_num [testParams]) (by norm_num [testParams]) ?_ ?_ hle
    hroots hz hp0 hx0
  · rw [testParams_betaStar]
    norm_num [testParams]
  · rw [testParams_betaStar]
    norm_num

/-- Conditional eventual `ε`-closeness to `OEE⁺`, assuming exactly two ordered roots. -/
theorem eventually_close_concrete {xm xp : ℝ} (hle : xm ≤ xp)
    (hroots : testParams.opinionatedRoots = {xm, xp}) {z : ℝ → Fin 2 → ℝ}
    (hz : IsForwardSolution testParams.field z) (hp0 : z 0 0 ∈ Ioo 0 1)
    (hx0 : z 0 1 ∈ Ioo 0 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ T, ∀ t, T ≤ t → dist (z t) (testParams.oee xp) < ε :=
  Metric.tendsto_atTop.mp (tendsto_oee_concrete hle hroots hz hp0 hx0) ε hε

/-- Sanity check: a root exists on each side of the indifferent axis for the concrete
instance. -/
theorem roots_exist_concrete :
    (∃ x ∈ Ioo (0:ℝ) 1, x ∈ testParams.opinionatedRoots) ∧
    (∃ x ∈ Ioo (-1:ℝ) 0, x ∈ testParams.opinionatedRoots) := by
  have hδ : (0:ℝ) < testParams.delta := by norm_num [testParams]
  have hu1 : testParams.u0 < 1 := by norm_num [testParams]
  have hA : 1 < testParams.kp + testParams.u0 := by norm_num [testParams]
  have hβs : testParams.betaStar < testParams.beta := by
    rw [testParams_betaStar]
    norm_num [testParams]
  exact ⟨exists_mem_opinionatedRoots_pos testParams hδ hu1 hA hβs,
    exists_mem_opinionatedRoots_neg testParams hδ hu1 hA hβs⟩

end DomainsTest.Biology.Epidemiology.OpinionDrivenSISTendstoOeeOfPos
