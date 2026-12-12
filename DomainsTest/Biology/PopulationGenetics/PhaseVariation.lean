/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.PhaseVariation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for phase-variable genes under reversible mutation and selection

One gene switching with probabilities `p = 1/4` and `q = 3/8`, with fitness `1` in its first
state and `2` in its second: the square root in the closed form is `1`, the stationary frequency
of the first state is `1/3`, below the mutation-only value `q / (p + q) = 3/5`, and the law
`(1/3, 2/3)` is stationary and the limit from every initial distribution. Under mutation alone,
two genes with `p = 1/4` and `q = 1/2` converge to the product of the laws `(2/3, 1/3)`. Every
positive fitness vector on two genes has a stationary distribution. With equal fitnesses `3` the
closed form gives `q / (p + q) = 2/3`, and with fitness `-1` its denominator vanishes.
-/

@[expose] public section

open Filter Topology
open Domains.Biology.PopulationGenetics.PhaseVariation

namespace DomainsTest.Biology.PopulationGenetics.PhaseVariation

-- The closed form for `p = 1/4`, `q = 3/8`, `γ¹ = 1`, `γ² = 2`.
theorem stationaryFreq_quarter : stationaryFreq (1 / 4) (3 / 8) 1 2 = 1 / 3 := by
  have h : √((1 * (1 / 4) + 2 * (3 / 8)) ^ 2 + 2 * (1 * (1 / 4) - 2 * (3 / 8)) * (2 - 1) +
      (2 - 1) ^ 2 : ℝ) = 1 := by
    norm_num
  rw [stationaryFreq, stationaryDenom, h]
  norm_num

-- Selection for the second state lowers the frequency of the first below `q / (p + q) = 3/5`.
example : stationaryFreq (1 / 4) (3 / 8) 1 2 < (3 / 8) / (1 / 4 + 3 / 8) := by
  rw [stationaryFreq_quarter]
  norm_num

-- The law `(1/3, 2/3)` of one gene is stationary and the limit from every initial distribution.
example (π₀ : (Fin 1 → Fin 2) → ℝ) (h0 : ∀ x, 0 ≤ π₀ x) (h1 : ∑ x, π₀ x = 1) :
    selectionStep (ℓ := 1) (fun _ => 1 / 4) (fun _ => 3 / 8) (fun y => ∏ i, ![(1 : ℝ), 2] (y i))
        (productLaw fun _ => 1 / 3) = productLaw (ℓ := 1) (fun _ => 1 / 3) ∧
      Tendsto (fun n => (selectionStep (ℓ := 1) (fun _ => 1 / 4) (fun _ => 3 / 8)
        (fun y => ∏ i, ![(1 : ℝ), 2] (y i)))^[n] π₀) atTop
        (𝓝 (productLaw (ℓ := 1) fun _ => 1 / 3)) := by
  obtain ⟨-, -, hmult, -, -⟩ := stationary_distribution (p := fun _ : Fin 1 => (1 / 4 : ℝ))
    (q := fun _ => 3 / 8) (fun _ => by norm_num) (fun _ => by norm_num)
  obtain ⟨-, -, -, hfix, hconv⟩ := hmult (fun _ => ![1, 2]) fun _ j => by
    fin_cases j <;> norm_num
  have hx : (fun i : Fin 1 => stationaryFreq ((fun _ => (1 / 4 : ℝ)) i) ((fun _ => 3 / 8) i)
      ((fun _ => ![(1 : ℝ), 2]) i 0) ((fun _ => ![(1 : ℝ), 2]) i 1)) = fun _ => 1 / 3 := by
    funext i
    simpa using stationaryFreq_quarter
  rw [hx] at hfix hconv
  exact ⟨hfix, hconv π₀ h0 h1⟩

-- Under mutation alone, two genes with `p = 1/4`, `q = 1/2` converge to `(2/3, 1/3) ⊗ (2/3, 1/3)`.
example (π₀ : (Fin 2 → Fin 2) → ℝ) (h0 : ∀ x, 0 ≤ π₀ x) (h1 : ∑ x, π₀ x = 1) :
    Tendsto (fun n => (mutationStep (fun _ => 1 / 4) (fun _ => 1 / 2))^[n] π₀) atTop
      (𝓝 fun y => ∏ i, if y i = 0 then (2 / 3 : ℝ) else 1 / 3) := by
  have h := (stationary_distribution (p := fun _ : Fin 2 => (1 / 4 : ℝ)) (q := fun _ => 1 / 2)
    (fun _ => by norm_num) (fun _ => by norm_num)).1 π₀ h0 h1
  have e : (fun y : Fin 2 → Fin 2 => ∏ i, if y i = 0 then (2 / 3 : ℝ) else 1 / 3) =
      fun y => ∏ i,
        if y i = 0 then (1 / 2 : ℝ) / (1 / 4 + 1 / 2) else (1 / 4) / (1 / 4 + 1 / 2) := by
    norm_num
  rw [e]
  exact h

-- Every positive fitness vector on two genes has a stationary distribution.
example (γ : (Fin 2 → Fin 2) → ℝ) (hγ : ∀ y, 0 < γ y) :
    ∃ π : (Fin 2 → Fin 2) → ℝ, (∀ y, 0 < π y) ∧ ∑ y, π y = 1 ∧
      selectionStep (fun _ => 1 / 4) (fun _ => 1 / 2) γ π = π := by
  obtain ⟨-, hsel, -⟩ := stationary_distribution (p := fun _ : Fin 2 => (1 / 4 : ℝ))
    (q := fun _ => 1 / 2) (fun _ => by norm_num) (fun _ => by norm_num)
  obtain ⟨π, hpos, h1, hfix, -⟩ := hsel γ hγ
  exact ⟨π, hpos, h1, hfix⟩

-- Equal fitnesses `3` give the mutation-only value `q / (p + q) = 2/3`.
example : stationaryFreq (1 / 4) (1 / 2) 3 3 = 2 / 3 := by
  have h := (stationary_distribution (p := fun _ : Fin 1 => (1 / 4 : ℝ)) (q := fun _ => 1 / 2)
    (fun _ => by norm_num) (fun _ => by norm_num)).2.2.2.1 0 3 (by norm_num)
  rw [h]
  norm_num

-- With fitness `-1` in both states, the denominator of the closed form vanishes.
example : stationaryDenom (1 / 4) (1 / 2) (-1) (-1) = 0 :=
  (stationary_distribution (p := fun _ : Fin 1 => (1 / 4 : ℝ)) (q := fun _ => 1 / 2)
    (fun _ => by norm_num) (fun _ => by norm_num)).2.2.2.2 0

end DomainsTest.Biology.PopulationGenetics.PhaseVariation
