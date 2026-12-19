/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.LeadChangesForPrimePairsAtGapsTwoAndSix

import Mathlib

example :
    let C (x h : ℕ) := Nat.count (fun p ↦ Nat.Prime p ∧ Nat.Prime (p + h)) (x + 1)
    let D (x : ℕ) : ℤ := 2 * (C x 2 : ℤ) - C x 6
    D 1000 = -4 ∧ D 10000 = -1 := by
  intro C D
  have h := MetaMathlibExt.lead_changes_for_prime_pairs_at_gaps_two_and_six
  have a : (C 1000 2, C 1000 6) = (35, 74) := h.2.1
  have b : (C 10000 2, C 10000 6) = (205, 411) := h.2.2.1
  dsimp only [D]; rw [(Prod.mk.inj a).1, (Prod.mk.inj a).2, (Prod.mk.inj b).1, (Prod.mk.inj b).2]
  decide
