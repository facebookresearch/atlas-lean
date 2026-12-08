/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Physics.FluidMechanics.IdealSettler
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Ideal-settler capture checks

For length 4, width 3, depth 6 and volumetric flow 36, the horizontal speed is 2,
the outlet time is 2 and the overflow rate is 3. Check the trajectories directly,
then use the theorem separately as a client.
-/

open Domains.Physics.FluidMechanics.IdealSettler

-- Even a rising particle is captured on entry if it starts on the floor.
example : FloorContact 4 2 (-1) 0 0 := by norm_num [FloorContact]

-- From the surface at the critical speed, contact occurs only at the outlet.
example (t : ℝ) : FloorContact 4 2 3 6 t ↔ t = 2 := by
  constructor
  · intro ⟨_, _, hz⟩
    linarith
  · rintro rfl
    norm_num [FloorContact]

-- A subcritical particle can be captured below the surface, but not from the surface.
example : FloorContact 4 2 2 2 1 := by norm_num [FloorContact]

example : ¬ ∃ t, FloorContact 4 2 2 6 t := by
  rintro ⟨t, _, hx, hz⟩
  linarith

-- A rising or stationary particle cannot contact the floor from a positive height.
example : ¬ ∃ t, FloorContact 4 2 (-1) 1 t := by
  rintro ⟨t, ht, _, hz⟩
  linarith

example : ¬ ∃ t, FloorContact 4 2 0 1 t := by norm_num [FloorContact]

-- At the overflow rate, direct substitution gives contact for every allowed entry height.
example : ∀ z₀ ∈ Set.Icc (0 : ℝ) 6, ∃ t, FloorContact 4 2 3 z₀ t := by
  intro z₀ hz₀
  have hnonneg := hz₀.1
  have hmax := hz₀.2
  exact ⟨z₀ / 3, by linarith, by linarith, by linarith⟩

-- Client: apply the all-heights criterion at a supercritical speed.
example : ∀ z₀ ∈ Set.Icc (0 : ℝ) 6, ∃ t, FloorContact 4 2 4 z₀ t := by
  obtain ⟨_, _, _, hall, _⟩ := capture_in_ideal_settler
    (L := 4) (W := 3) (H := 6) (Q := 36) (vₜ := 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  intro z₀ hz₀
  have h := hall.mpr (by norm_num) z₀ hz₀
  norm_num at h
  exact h
