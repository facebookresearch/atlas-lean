/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.SeasonalHoneyBeeColony

/-!
# Tests for the seasonal honey bee colony model

Check both roots in a constant example, the peak and trough thresholds,
and a stationary solution of the scalar and mite-coupled ODEs.
-/

namespace DomainsTest.Biology.Ecology.SeasonalHoneyBeeColony

open Domains.Biology.Ecology.SeasonalHoneyBeeColony

private noncomputable def constantExample : Parameters where
  meanRate := 5 / 2
  mortality := 1
  halfSaturation := 1
  intensity := 0
  seasonLength := 12
  peakPhase := 3

example : criticalRate constantExample = 2 := by
  norm_num [criticalRate, constantExample]

private lemma discriminant_root : Real.sqrt ((5 / 2 : ℝ) ^ 2 - 4 * 1 ^ 2 * 1) = 3 / 2 := by
  have h : (5 / 2 : ℝ) ^ 2 - 4 * 1 ^ 2 * 1 = (3 / 2 : ℝ) ^ 2 := by norm_num
  rw [h, Real.sqrt_sq (by norm_num)]

example : lowerRoot constantExample constantExample.meanRate = 1 / 2 := by
  change ((5 / 2 : ℝ) - Real.sqrt ((5 / 2 : ℝ) ^ 2 - 4 * 1 ^ 2 * 1)) / (2 * 1) = 1 / 2
  rw [discriminant_root]
  norm_num

example : upperRoot constantExample constantExample.meanRate = 2 := by
  change ((5 / 2 : ℝ) + Real.sqrt ((5 / 2 : ℝ) ^ 2 - 4 * 1 ^ 2 * 1)) / (2 * 1) = 2
  rw [discriminant_root]
  norm_num

example (t : ℝ) : beeRHS constantExample t (1 / 2) = 0 := by
  norm_num [beeRHS, layingRate, recruitment, constantExample]

example (t : ℝ) : beeRHS constantExample t 2 = 0 := by
  norm_num [beeRHS, layingRate, recruitment, constantExample]

example : IsBeeSolution constantExample (fun _ => 2) := by
  intro t _
  refine ⟨by norm_num, ?_⟩
  have rhs : beeRHS constantExample t 2 = 0 := by
    norm_num [beeRHS, layingRate, recruitment, constantExample]
  rw [rhs]
  exact (hasDerivAt_const t (2 : ℝ)).hasDerivWithinAt

example : IsCoupledSolution constantExample 1 1 (fun _ => (2, 0)) := by
  intro t _
  refine ⟨⟨by norm_num, le_rfl⟩, ?_⟩
  have rhs : coupledRHS constantExample 1 1 t (2, 0) = 0 := by
    ext <;> norm_num [coupledRHS, beeRHS, layingRate, recruitment, constantExample]
  rw [rhs]
  exact (hasDerivAt_const t ((2, 0) : ℝ × ℝ)).hasDerivWithinAt

private noncomputable def peakBoundary : Parameters :=
  { constantExample with meanRate := 4 / 3, intensity := 1 / 2 }

private noncomputable def troughBoundary : Parameters :=
  { constantExample with meanRate := 4, intensity := 1 / 2 }

example : peakRate peakBoundary = criticalRate peakBoundary := by
  norm_num [peakRate, peakBoundary, criticalRate, constantExample]

example : troughRate troughBoundary = criticalRate troughBoundary := by
  norm_num [troughRate, troughBoundary, criticalRate, constantExample]

example : lowerRoot troughBoundary (troughRate troughBoundary) = 1 := by
  norm_num [lowerRoot, troughRate, troughBoundary, constantExample]

end DomainsTest.Biology.Ecology.SeasonalHoneyBeeColony
