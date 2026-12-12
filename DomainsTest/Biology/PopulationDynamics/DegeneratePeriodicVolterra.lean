/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationDynamics.DegeneratePeriodicVolterra
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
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

example (P : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (Q : Set (ℝ × ℝ)) :
    ¬ HasSymbolicDynamics P 1 Q := fun h => (by decide : ¬ 2 ≤ 1) h.1

-- An identity return map cannot encode the word which changes from 0 to 1.
example (Q : Set (ℝ × ℝ)) : ¬ HasSymbolicDynamics (1 : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) 2 Q := by
  rintro ⟨_, H, _, hd, words⟩
  let s : ℤ → Fin 2 := fun k => if k = 0 then 0 else 1
  obtain ⟨p, _, hp⟩ := (words s).1
  have h₀ : p ∈ H 0 := by simpa [s] using hp (0 : ℤ)
  have h₁ : p ∈ H 1 := by simpa [s] using hp (1 : ℤ)
  exact Set.disjoint_left.mp (hd 0 1 (by decide)) h₀ h₁

-- Two solutions from the same initial pair cannot choose different endpoints for one return map.
example {r T : ℝ} {α β f g : ℝ → ℝ} {P : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
    (hP : IsPoincareMap r T α β f g P) {z w : ℝ → ℝ × ℝ}
    (hz : IsPlanarSolutionOn r α β f g (Icc 0 T) z)
    (hw : IsPlanarSolutionOn r α β f g (Icc 0 T) w) (h₀ : z 0 = w 0) : z T = w T :=
  ((hP.2 _ _).mpr ⟨z, h₀, rfl, hz⟩).symm.trans ((hP.2 _ _).mpr ⟨w, rfl, rfl, hw⟩)

-- All coefficient and schedule assumptions also hold for one season with zero predator mass.
example : SeasonalWeights 1 (fun _ => 1) (fun _ => 0) ∧
    HasSeasons (fun _ => 1) (fun _ => 0) 0 1 [(true, 1)] ∧
    [(true, (1 : ℝ))].IsChain (fun s t => s.1 ≠ t.1) ∧
    HasCyclicMass [(true, 1)] 1 ∧ ¬ 2 ≤ [(true, (1 : ℝ))].length := by
  refine ⟨?_, ⟨1, ⟨zero_lt_one, le_rfl⟩, zero_lt_one, ⟨fun _ _ => rfl, ?_⟩, rfl⟩,
    by simp, Or.inr (Or.inl ⟨true, rfl⟩), by decide⟩
  · refine ⟨zero_lt_one, continuous_const, continuous_const, fun _ => rfl, fun _ => rfl,
      fun _ => ⟨zero_le_one, le_rfl⟩, ?_⟩
    change MeasureTheory.volume (tsupport (fun _ : ℝ => (1 : ℝ)) ∩ tsupport (0 : ℝ → ℝ)) = 0
    simp
  · simp

-- Relative to T = 3π, cosine has forcing order two but the shorter real period 2π.
example : HasForcingOrder Real.cos (3 * π) 2 ∧ Function.Periodic Real.cos (2 * π) ∧
    2 * π < (2 : ℝ) * (3 * π) := by
  refine ⟨⟨by positivity, by decide, ?_, ?_⟩, Real.cos_periodic, by linarith [Real.pi_pos]⟩
  · have h := Real.cos_periodic.nat_mul 3
    norm_num only [Nat.cast_ofNat] at h ⊢
    rwa [show (2 : ℝ) * (3 * π) = 3 * (2 * π) by ring]
  · intro j hj hj₂ h
    have hj₁ : j = 1 := by omega
    subst j
    have he := h 0
    norm_num [show 3 * π = π + 2 * π by ring, Real.cos_add_two_pi] at he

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
