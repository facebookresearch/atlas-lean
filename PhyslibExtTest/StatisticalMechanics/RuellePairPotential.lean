/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.StatisticalMechanics.RuellePairPotential

/-!

# Tests for Ruelle stability, temperedness, and superstability

-/

@[expose] public section

open WantedExt.StatisticalMechanics

namespace PhyslibExtTest.StatisticalMechanics.RuellePairPotential

/-!

## A. The defining characterizations

-/

/-- The zero potential is stable, with constant `B = 0`. -/
example (d : ℕ) (hd : 1 ≤ d) :
    (ruelle_pair_potential_properties d hd (fun _ => 0) (fun _ => by simp)
      measurable_const.nullMeasurable (fun _ => rfl)).1.1 := by
  rw [(ruelle_pair_potential_properties d hd (fun _ => 0) (fun _ => by simp)
    measurable_const.nullMeasurable (fun _ => rfl)).2.1]
  refine ⟨0, le_rfl, fun N _ x => ?_⟩
  simp [ruellePairEnergy]

/-- A superstable potential has a positive quadratic constant. -/
example (d : ℕ) (hd : 1 ≤ d) (Φ : EuclideanSpace ℝ (Fin d) → EReal) (h₁ : ∀ z, Φ z ≠ ⊥)
    (h₂ : MeasureTheory.NullMeasurable Φ MeasureTheory.volume) (h₃ : ∀ z, Φ (-z) = Φ z)
    (h : (ruelle_pair_potential_properties d hd Φ h₁ h₂ h₃).1.2.2) :
    ∃ A : ℝ, 0 < A := by
  obtain ⟨A, _, hA, _⟩ := ((ruelle_pair_potential_properties d hd Φ h₁ h₂ h₃).2.2.2).1 h
  exact ⟨A, hA⟩

end PhyslibExtTest.StatisticalMechanics.RuellePairPotential
