/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.DistrictSeatVoteRegion
import Mathlib.Tactic

open MathlibExt.GameTheory.DistrictSeatVoteRegion

example : ¬∃ S : Finset (Fin 3), S.card=3 ∧ ∃ v : Fin 3 → ℕ,
    (∀ i, v i ≤ 2 * 2 + 1 ∧ (i ∈ S ↔ 2 + 1 ≤ v i)) ∧ (∑ i, v i) = 8 := by rw [seats]; decide
