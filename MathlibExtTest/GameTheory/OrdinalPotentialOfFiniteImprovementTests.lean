/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.OrdinalPotentialOfFiniteImprovement

/-!
# Tests for ordinal potentials of tie-free games with the finite improvement property

A one-player game with strategies `false` (cost `0`) and `true` (cost `1`) has an exact potential,
hence the finite improvement property, and no ties, so it has an ordinal potential.
-/

open MathlibExt.GameTheory.PotentialGame

namespace MathlibExtTest.GameTheory.OrdinalPotentialOfFiniteImprovementTests

/-- Cost `1` for `true` and `0` for `false`. -/
noncomputable def cost : Unit → (∀ _ : Unit, Bool) → ℝ := fun _ s => if s () then 1 else 0

example : ∃ Φ, IsOrdinalPotential cost Φ := by
  have hexact : IsExactPotential cost (cost ()) := fun s i a => by cases i; rfl
  refine exists_isOrdinalPotential_of_wellFounded hexact.wellFounded_improvingMove ?_
  intro i s a b hab
  cases i
  cases a <;> cases b <;> simp_all [cost]

end MathlibExtTest.GameTheory.OrdinalPotentialOfFiniteImprovementTests
