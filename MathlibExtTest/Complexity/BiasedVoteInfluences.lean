/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.BiasedVoteInfluences
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example (p : Set.Ioo (0 : ℝ) 1) (f : BoolCube 3 → ℝ) (sg : ∀ x, f x = 1 ∨ f x = -1)
    (h : Monotone f) := (biased_vote_influences p f sg).2.2 h (1 : Fin 3)
