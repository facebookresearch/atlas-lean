/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.ThreeSubgroups

/-! # Tests for the three subgroups lemma modulo a normal subgroup -/

open Subgroup
open scoped commutatorElement

variable {G : Type*} [Group G]

-- At the trivial subgroup this recovers the left-nested Mathlib statement.
example {A B C : Subgroup G} (hA : ⁅⁅B, C⁆, A⁆ = ⊥) (hB : ⁅⁅C, A⁆, B⁆ = ⊥) :
    ⁅⁅A, B⁆, C⁆ = ⊥ := by
  have h : ⁅C, ⁅A, B⁆⁆ ≤ (⊥ : Subgroup G) :=
    commutator_commutator_le_of_rotate
      (by simpa only [commutator_comm A] using hA.le)
      (by simpa only [commutator_comm B] using hB.le)
  exact le_bot_iff.mp (by simpa only [commutator_comm C] using h)

-- The normal subgroup can be an arbitrary kernel; the three input subgroups are unrestricted.
example {H : Type*} [Group H] (f : G →* H) {A B C : Subgroup G}
    (hA : ⁅A, ⁅B, C⁆⁆ ≤ f.ker) (hB : ⁅B, ⁅C, A⁆⁆ ≤ f.ker)
    {a b c : G} (ha : a ∈ A) (hb : b ∈ B) (hc : c ∈ C) :
    f ⁅c, ⁅a, b⁆⁆ = 1 :=
  (commutator_commutator_le_of_rotate hA hB)
    (commutator_mem_commutator hc (commutator_mem_commutator ha hb))
