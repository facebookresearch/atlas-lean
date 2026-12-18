/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.SoficGroups

/-! # Tests for sofic groups -/

namespace MathlibExtTest.GroupTheory.SoficGroups

open MathlibExt.GroupTheory.ExistenceOfNonsoficGroupsWanted

/-- Soficity unfolds to sofic approximations for every finite set and positive tolerance. -/
example (G : Type) [Group G] : IsSofic G ↔ ∀ (F : Finset G) (ε : ℝ), 0 < ε →
    ∃ (k : ℕ) (φ : G → Equiv.Perm (Fin (k + 1))), IsSoficApproximation F ε k φ := Iff.rfl

end MathlibExtTest.GroupTheory.SoficGroups
