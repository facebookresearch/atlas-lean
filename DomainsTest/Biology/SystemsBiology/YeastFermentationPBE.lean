/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.SystemsBiology.YeastFermentationPBE
import Mathlib.Tactic.NormNum

/-! # Boundary and consistency checks for the wine fermentation model -/

@[expose] public section

open YeastFermentation Set MeasureTheory
open MathlibExt.Biology.Dynamics.MichaelisMenten (mmRate)

-- Starving oxygen uptake is zero; growth, in contrast, keeps its positive oxygen offset.
example (q : Parameters) (T N S m : ℝ) : q.growth 0 T N S 0 m = 0 ∧
    q.growth q.epsilon T N S 0 m = ((q.mu.1 : ℝ) * T - q.mu.2) * mmRate 1 q.kN N *
      mmRate 1 q.kS₁ S * q.epsilon.1 * m := by simp [Parameters.growth, mmRate]

-- At positive concentrations the two growth rates are distinct, and ethanol inhibits production.
example (q : Parameters) :
    let k : Ioi (0 : ℝ) := ⟨1, zero_lt_one⟩
    let r := { q with
      mu := (2, 0)
      alcohol := (1, 0)
      inhibition := (1, 5)
      kN := k
      kS₁ := k
      kO := k
      kS := k
      epsilon := k }
    r.growth r.epsilon 3 1 1 1 4 = 9 ∧ r.growth 0 3 1 1 1 4 = 3 ∧
      r.ethanolRate 3 1 2 4 = 3 ∧ r.ethanolRate 3 1 0 4 = 6 := by
  norm_num [Parameters.growth, Parameters.ethanolRate, mmRate]

-- At the two breakpoints the division rate takes the outer branch values.
example (q : Parameters) : q.divisionRate q.transition = 0 ∧
    q.divisionRate q.division = q.gamma := by
  have h : (q.transition : ℝ) < q.division := q.lt_division
  simp [Parameters.divisionRate, not_le.mpr h]

-- No lower cutoff is needed to make ethanol mortality vanish exactly at tolerance.
example (q : Parameters) : q.ethanolDeath q.tolerance = 0 := by simp [Parameters.ethanolDeath]

-- (2.6) is not automatically normalized: an inactive parent has no daughter density at all.
example (q : Parameters) : (∫ x in (q.lo : ℝ)..q.hi, q.partition x q.transition) = 0 := by
  simp [Parameters.partition]

-- A sterile batch with nonzero substrate is an actual solution, not just a tuple of rates.
private def sterile : State := ⟨fun _ _ ↦ 0, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 0⟩

example (q : Parameters) (T : ℝ) (hμ : 0 ≤ (q.mu.1 : ℝ) * T - q.mu.2)
    (hβ : 0 ≤ (q.alcohol.1 : ℝ) * T - q.alcohol.2)
    (hK : 0 ≤ (q.inhibition.2 : ℝ) - q.inhibition.1 * T) :
    IsSolution q sterile (fun _ ↦ T) (fun _ ↦ 0) 1 1 1 1 := by
  have hf (s : ℝ) : q.flux sterile (fun _ ↦ T) s = fun _ ↦ (0 : ℝ) := by
    funext m
    simp [Parameters.flux, sterile]
  constructor
  · exact zero_lt_one
  · simp [sterile, EqOn]
  · exact ⟨fun _ _ ↦ continuousOn_const, continuousOn_const, continuousOn_const,
      continuousOn_const, continuousOn_const⟩
  · simp [sterile]
  · exact fun _ _ ↦ ⟨hμ, hβ, hK⟩
  · exact fun _ _ ↦ intervalIntegrable_const
  · simp [Parameters.flux, sterile]
  · intro t _ m _
    rw [hf]
    exact differentiableAt_const (𝕜 := ℝ) 0
  · intro t _ m _
    simp only [GrowthFragmentation.balanceRate, hf]
    simpa [Parameters.divisions, sterile] using hasDerivAt_const t (0 : ℝ)
  · intro t _
    simp [Parameters.flux, sterile, hasDerivAt_const]
  · intro t _
    simp [sterile, hasDerivAt_const]
