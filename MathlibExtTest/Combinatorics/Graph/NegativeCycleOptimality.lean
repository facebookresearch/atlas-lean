/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Graph.NegativeCycleOptimality
import Mathlib.Tactic.NormNum

open MathlibExt.Combinatorics.Graph.ArcNetwork MathlibExt.Combinatorics.Graph.ArcNetwork.MinCostFlow
open Matrix

-- A unit-cost loop can carry any flow within its bounds without changing the balance.
private abbrev tip : Unit → Unit := id

private theorem balance (f : Unit → ℝ) : (incidenceMatrix tip tip) *ᵥ f = -(0 : Unit → ℝ) := by
  ext; simp [Matrix.mulVec, dotProduct, incidenceMatrix]

-- At the upper bound the residual reverse loop has cost -1, so the flow is not optimal.
example : ¬∀ g : Unit → ℝ, 0 ≤ g ∧ g ≤ 1 ∧ (incidenceMatrix tip tip) *ᵥ g = -0 →
    (1 : Unit → ℝ) ⬝ᵥ 1 ≤ (1 : Unit → ℝ) ⬝ᵥ g := by
  intro h
  let a : ResidualArc (0 : Unit → ℝ) 1 1 := ⟨.inr (), by norm_num [residualCapacity]⟩
  have hcycle : IsElementaryCycle (ResidualArc.tail tip tip) (ResidualArc.head tip tip) () [a] := by
    simp [IsElementaryCycle, IsArcWalk, a, ResidualArc.tail, ResidualArc.head, tip]
  have hnonneg := (negative_cycle_optimality tip tip 0 1
    ⟨(by intro x; exact zero_le_one), le_rfl, balance 1⟩).1.mp h () [a] hcycle
  norm_num [ResidualArc.cost, a] at hnonneg

-- A signed lower bound is allowed. At that bound only the positive-cost forward arc is active.
example : ∀ g : Unit → ℝ, -1 ≤ g ∧ g ≤ 2 ∧ (incidenceMatrix tip tip) *ᵥ g = -0 →
    (1 : Unit → ℝ) ⬝ᵥ (-1) ≤ (1 : Unit → ℝ) ⬝ᵥ g := by
  have h := negative_cycle_optimality (l := -1) (u := 2) (f := -1) tip tip 0 1
    ⟨le_rfl, by intro x; norm_num, balance (-1)⟩
  apply h.1.mpr (h.2.mpr ⟨0, ?_⟩)
  rintro ⟨e | e, ha⟩
  · norm_num [ResidualArc.cost]
  · norm_num [residualCapacity] at ha

-- Sending one unit from false to true realizes supply +1 at the tail and -1 at the head.
example : let t : Unit → Bool := fun _ ↦ false
    let h : Unit → Bool := fun _ ↦ true
    let b : Bool → ℝ := fun v ↦ if v then -1 else 1
    ∀ g : Unit → ℝ, 0 ≤ g ∧ g ≤ 2 ∧ (incidenceMatrix t h) *ᵥ g = -b →
      (1 : Unit → ℝ) ⬝ᵥ 1 ≤ (1 : Unit → ℝ) ⬝ᵥ g := by
  dsimp only
  have H := negative_cycle_optimality (l := 0) (u := 2) (f := 1)
    (fun _ : Unit ↦ false) (fun _ ↦ true) (fun v ↦ if v then -1 else 1) 1
    ⟨by intro e; norm_num, by intro e; norm_num, by
      ext v; cases v <;> norm_num [mulVec, dotProduct, incidenceMatrix]⟩
  apply H.1.mpr (H.2.mpr ⟨fun v ↦ if v then 1 else 0, ?_⟩)
  rintro ⟨e | e, ha⟩ <;> norm_num [ResidualArc.cost, ResidualArc.tail, ResidualArc.head]
