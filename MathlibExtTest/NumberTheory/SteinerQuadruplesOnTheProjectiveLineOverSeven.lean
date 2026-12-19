/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SteinerQuadruplesOnTheProjectiveLineOverSeven

open MetaMathlibExt

example : ∃ B : Set (Finset (Fin 8)), B.ncard = 14 ∧
    ∀ t : Finset (Fin 8), t.card = 3 → {s ∈ B | t ⊆ s}.ncard = 1 := by
  obtain ⟨counts, _, incidence, _⟩ :=
    the_two_steiner_quadruple_systems_on_the_projective_line_over_seven
  exact ⟨_, counts 1, fun t h ↦ incidence t h 1⟩
