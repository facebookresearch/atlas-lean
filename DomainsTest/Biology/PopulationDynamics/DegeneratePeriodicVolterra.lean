/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationDynamics.DegeneratePeriodicVolterra
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Checks for the order of seasons and the first Volterra subharmonic -/

@[expose] public section

open DegeneratePeriodicVolterra Real Set

-- Unit prey weight and zero predator weight on one full unit of time.
example : HasSeasons (fun _ => 1) (fun _ => 0) 0 1 [(true, 1)] := by
  refine ⟨1, ⟨zero_lt_one, le_rfl⟩, zero_lt_one, ⟨fun _ _ => rfl, ?_⟩, rfl⟩
  simp

-- Zero interaction fixes every point, unlike a strictly positive interaction.
example (p : ℝ × ℝ) : seasonMap 0 [(true, 1), (false, 2)] p = p := by
  simp [seasonMap, seasonStep]

-- The equilibrium really does solve the differential equations, for every real weight pair.
example (r : ℝ) (α β : ℝ → ℝ) : IsPositiveSolution r α β (fun _ => (1, 1)) := by
  intro t
  simp [hasDerivAt_const]

-- The equilibrium is excluded from nontrivial data; a single symbol does not give a horseshoe.
example (r T : ℝ) (α β : ℝ → ℝ) : (1, 1) ∉ periodicData r α β T := fun h => h.1 rfl

example (r T : ℝ) (α β f g : ℝ → ℝ) (Q : Set (ℝ × ℝ)) :
    ¬ HasSymbolicDynamics r T α β f g 1 Q := fun h => (by decide : ¬ 2 ≤ 1) h.1

-- Two pieces of the same season at the period boundary contribute together, not separately.
example : HasCyclicMass [(true, 1), (false, 3), (true, 2)] 3 := by
  refine Or.inr (Or.inr ⟨(true, 1), [(false, 3)], (true, 2), rfl, ?_, ?_⟩)
  · simp
  · norm_num

-- With equal unit masses and r = 2 log 3 the two diagonals 1/2 and 3/2 form one two-cycle.
example : let P := seasonMap (2 * log 3) [(true, 1), (false, 1)]
    P (1 / 2, 1 / 2) = (3 / 2, 3 / 2) ∧ P (3 / 2, 3 / 2) = (1 / 2, 1 / 2) := by
  let r := 2 * log 3
  have h₃ : exp (log 3) = 3 := exp_log (by norm_num)
  have up (a : ℝ) (ha : a * r * 1 = log 3) : (1 / 2 : ℝ) * exp (a * r * 1) = 3 / 2 := by
    rw [ha, h₃]
    norm_num
  have down (a : ℝ) (ha : a * r * 1 = -log 3) : (3 / 2 : ℝ) * exp (a * r * 1) = 1 / 2 := by
    rw [ha, exp_neg, h₃]
    norm_num
  have h₁ := up (1 - 1 / 2) (by dsimp [r]; ring)
  have h₂ := up (3 / 2 - 1) (by dsimp [r]; ring)
  have h₃' := down (1 - 3 / 2) (by dsimp [r]; ring)
  have h₄ := down (1 / 2 - 1) (by dsimp [r]; ring)
  constructor
  · apply Prod.ext h₁
    change 1 / 2 * exp ((1 / 2 * exp ((1 - 1 / 2) * r * 1) - 1) * r * 1) = 3 / 2
    rw [h₁, h₂]
  · apply Prod.ext h₃'
    change 3 / 2 * exp ((3 / 2 * exp ((1 - 3 / 2) * r * 1) - 1) * r * 1) = 1 / 2
    rw [h₃', h₄]
