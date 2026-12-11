/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.PrenexSentenceShared

open MathlibExt.GroupTheory.PrenexSentenceShared

-- The empty word evaluates to `1` under every assignment.
example {G : Type} [Group G] (x : ℕ → G) : evalWord x [] = 1 := by
  simp [evalWord, ← FreeGroup.one_eq_mk]

-- The one-letter word `x₀` evaluates to the value assigned to `x₀`.
example {G : Type} [Group G] (x : ℕ → G) : evalWord x [(0, true)] = x 0 := by
  show FreeGroup.lift x (FreeGroup.of 0) = x 0
  simp

-- `∀ x₀, x₀ = 1` holds in every trivial group.
example (G : Type) [Group G] [Subsingleton G] :
    PrenexSentence.HoldsIn ([true], [[(true, [(0, true)])]]) G := by
  simp [PrenexSentence.HoldsIn, realizePrenex, CNF.HoldsAt, eq_iff_true_of_subsingleton]
