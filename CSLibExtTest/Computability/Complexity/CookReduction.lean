/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Complexity.CookReduction
import CSLibExt.Computability.Complexity.Basic

open Cslib.Complexity MetaMathlibExt.ComplexityTheory

-- Identity and the constant-one query budget give a Cook reduction for every binary language.
example (L : DecisionProblem) : PolyTuringRed L L := (PolyManyOneRed.refl L).polyTuringRed

-- A single query returns either oracle answer, not just the accepting one.
example {L K : DecisionProblem} (h : PolyManyOneRed L K) :
    ∃ (f : List Bool → List Bool) (final : List Bool × List (List Bool × Bool) → Bool),
      ∀ x b, final (x, [(f x, b)]) = b := by
  obtain ⟨f, _, final, _, _, hreturn, _⟩ := h.exists_oneQuery
  exact ⟨f, final, hreturn⟩
