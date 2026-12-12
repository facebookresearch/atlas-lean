/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationDynamics.AdaptiveWalkInvasion
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the adaptive-walk invasion recursion

Three types on a path `0 — 1 — 2`, with distance `|i − j|`.
-/

open Finset Domains.Biology.PopulationDynamics.AdaptiveWalkInvasion

private def dist3 (i j : Fin 3) : ℕ := if i ≤ j then j.val - i.val else i.val - j.val

-- Exponents `ρ = (0, 1, 2)` and fitnesses `f = (−1, 1/2, 2)`: types 1 and 2 invade, with ratios
-- `ρ/f = 2` and `1`, so the invasion step is `1`, attained at type 2.
private def ρ3 : Fin 3 → ℝ
  | 0 => 0
  | 1 => 1
  | 2 => 2

private noncomputable def f3 : Fin 3 → ℝ
  | 0 => -1
  | 1 => 1 / 2
  | 2 => 2

private theorem hne3 : (univ.filter fun y : Fin 3 => 0 < f3 y).Nonempty :=
  ⟨1, by simp [f3]⟩

example : invasionStep ρ3 f3 hne3 ≤ 1 := by
  unfold invasionStep
  have h := inf'_le (fun y => ρ3 y / f3 y) (s := univ.filter fun y : Fin 3 => 0 < f3 y)
    (mem_filter.mpr ⟨mem_univ (2 : Fin 3), by norm_num [f3]⟩)
  have e : ρ3 2 / f3 2 = 1 := by norm_num [ρ3, f3]
  exact le_of_le_of_eq h e

-- The invasion step multiplies each positive fitness into at most its exponent.
example : invasionStep ρ3 f3 hne3 * f3 1 ≤ ρ3 1 :=
  invasionStep_mul_le hne3 (by norm_num [f3])

-- Fitness of a type against a resident set, on a single resident.
example : invasionFitness (fun _ : Fin 3 => (3 : ℝ)) (fun _ _ => (1 : ℝ)) {0} (fun _ => (2 : ℝ)) 1
    = 1 := by
  simp [invasionFitness]; norm_num

-- The invader (type 2) reaches exponent 0 after a step `Δ = 1`.
private theorem hle3 : ∀ z, 0 < f3 z → (1 : ℝ) * f3 z ≤ ρ3 z := by
  intro z hz
  fin_cases z <;> first | (exfalso; norm_num [f3] at hz; done) | norm_num [f3, ρ3]

example : exponentStep dist3 ρ3 f3 1 2 = 0 :=
  exponentStep_invader dist3 (fun z => by fin_cases z <;> simp [dist3])
    (fun z => by fin_cases z <;> norm_num [ρ3]) (by norm_num) hle3 (by norm_num [f3, ρ3])

-- Type 1 ends at exponent `1/2`: `min (0 + 1 + 1, 1 + 0 − 1/2, 2 + 1 − 2) = 1/2`.
example : exponentStep dist3 ρ3 f3 1 1 = 1 / 2 := by
  unfold exponentStep
  apply le_antisymm
  · have h := inf'_le (fun z => ρ3 z + (dist3 z 1 : ℝ) - 1 * f3 z) (mem_univ (1 : Fin 3))
    have e : ρ3 1 + (dist3 1 1 : ℝ) - 1 * f3 1 = 1 / 2 := by norm_num [ρ3, f3, dist3]
    exact le_of_le_of_eq h e
  · rw [le_inf'_iff]
    intro z _
    fin_cases z <;> norm_num [ρ3, f3, dist3]
