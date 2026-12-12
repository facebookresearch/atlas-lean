/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.QuantumInfo.LocalDepolarizingEntanglement

open PhyslibExt.QuantumInfo.LocalDepolarizing

namespace PhyslibExtTest.QuantumInfo.LocalDepolarizingEntanglement

/-- First retention in both channel pairs. -/
private noncomputable abbrev half : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by constructor <;> norm_num⟩
/-- Second retention for the boundary example. -/
private noncomputable abbrev twoThirds : Set.Icc (0 : ℝ) 1 := ⟨2 / 3, by constructor <;> norm_num⟩
/-- Second retention for the Bell-state counterexample. -/
private noncomputable abbrev threeQuarters : Set.Icc (0 : ℝ) 1 :=
  ⟨3 / 4, by constructor <;> norm_num⟩

-- Neither retention alone is at most one third. Their product is exactly one third, though,
-- and the universal statement includes arbitrary, possibly mixed, entangled inputs.
example : (1 / 3 : ℝ) < half ∧ (1 / 3 : ℝ) < twoThirds ∧
    ∀ ρ : MState (Qubit × Qubit), ((depolarize half⊗ᶜᵖdepolarize twoThirds) ρ).IsSeparable := by
  refine ⟨by norm_num [half], by norm_num [twoThirds], ?_⟩
  exact (all_outputs_separable_iff _ _).mpr (by norm_num [half, twoThirds])

-- At product 3/8 the Bell pair retains entanglement. Product inputs do not, so the choice of
-- witness matters; the channel is not asserted to preserve entanglement for all inputs.
example (a b : MState Qubit) :
    ¬((depolarize half⊗ᶜᵖdepolarize threeQuarters) (MState.pure (Ket.MES Qubit))).IsSeparable ∧
    ((depolarize half⊗ᶜᵖdepolarize threeQuarters) (a ⊗ᴹ b)).IsSeparable := by
  constructor
  · intro h; have bad := (bell_output_separable_iff half threeQuarters).mp h
    norm_num [half, threeQuarters] at bad
  · rw [CPTPMap.prod_apply_prod]; exact MState.IsSeparable_prod _ _

end PhyslibExtTest.QuantumInfo.LocalDepolarizingEntanglement
