/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Biophysics.StratonovichSteadyVelocity
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Tactic.NormNum

/-! # Tests for the Stratonovich steady velocity -/

namespace DomainsTest.Biology.Biophysics.StratonovichSteadyVelocity

open WantedExt.Biology.OverdampedSmoluchowskiWanted
open WantedExt.Biology.Biophysics.StratonovichSteadyVelocityWanted

-- At zero force there is exactly one normalized zero-current density, even for nonflat U.
example {L : ℝ} (hL : 0 < L) (U : ℝ → ℝ) (hU : ContDiff ℝ 2 U)
    (hper : Function.Periodic U L) :
    ∃! P : ℝ → ℝ, ContDiff ℝ 1 P ∧ IsReducedDensity L (fun y _ ↦ P y) ∧
      ∀ x, probabilityCurrent 1 1 0 U (fun y _ ↦ P y) x 0 = 0 := by
  obtain ⟨⟨P, hp, hu⟩, -, hflux, -⟩ :=
    stratonovich_steady_velocity L 1 1 1 0 hL one_pos one_pos one_pos U hU hper
  refine ⟨P, ⟨hp.1, hp.2.1, fun x ↦ ?_⟩, ?_⟩
  · simpa using (hp.2.2 x).trans (hflux P hp).1
  · intro Q hq
    apply hu Q
    refine ⟨hq.1, hq.2.1, fun x ↦ ?_⟩
    simpa using (hq.2.2 x).trans (hq.2.2 0).symm

-- With a nonzero constant potential, the uniform density on a cell of length two
-- has velocity -2 under force -6 and friction 3, independently of the energy offset.
example : meanDriftVelocity 2 3 (-6) (fun _ ↦ 7) (fun _ _ ↦ 1 / 2) 0 = -2 := by
  obtain ⟨-, -, -, hflat, -⟩ := stratonovich_steady_velocity 2 3 1 1 (-6)
    (by norm_num) (by norm_num) one_pos one_pos (fun _ ↦ 7) contDiff_const (fun _ ↦ rfl)
  obtain ⟨-, hv⟩ := hflat (fun _ ↦ rfl) (by norm_num)
  have hr : IsReducedDensity 2 (fun _ _ ↦ (1 / 2 : ℝ)) := by
    intro t ht
    refine ⟨fun _ ↦ by norm_num, fun _ ↦ rfl, intervalIntegrable_const, ?_⟩
    norm_num [intervalIntegral.integral_const]
  have h := hv (fun _ ↦ 1 / 2) ⟨contDiff_const, hr, fun x ↦ by simp [probabilityCurrent]⟩
  exact h.2.trans (by norm_num)

-- In the zero gauge a negative force makes the inner integrand grow across the cell.
example (x : ℝ) : (∫ y in x..x + 1, Real.exp y) = Real.exp x * (Real.exp 1 - 1) := by
  obtain ⟨-, -, -, -, hinner⟩ := stratonovich_steady_velocity 1 1 1 1 (-1)
    one_pos one_pos one_pos one_pos (fun _ ↦ 0) contDiff_const (fun _ ↦ rfl)
  have h := hinner (fun _ ↦ rfl) (by norm_num) x
  norm_num [tiltedPotential] at h
  rw [h]
  ring

end DomainsTest.Biology.Biophysics.StratonovichSteadyVelocity
