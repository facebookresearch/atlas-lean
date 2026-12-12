/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ImprimitiveDirichletFourierSupportAtMixedLevels

open MetaMathlibExt DirichletCharacter Finset

example : ∃ χ : DirichletCharacter ℂ 8, χ.IsPrimitive ∧ χ (-1) = 1 ∧ χ 5 = -1 := by
  obtain ⟨χ, hp, he, hv, _⟩ :=
    the_fourier_support_of_an_imprimitive_dirichlet_character_at_mixed_prime_levels.2
  exact ⟨χ, hp, he, hv⟩
