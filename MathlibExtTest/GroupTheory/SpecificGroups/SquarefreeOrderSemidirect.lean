/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SpecificGroups.SquarefreeOrderSemidirect
import Mathlib.Data.Nat.Squarefree

/-- A group of squarefree order has cyclic commutator subgroup. -/
example {G : Type*} [Group G] [Finite G] (hG : Squarefree (Nat.card G)) :
    IsCyclic (commutator G) :=
  (squarefree_card_semidirect_cyclic hG).1

/-- A group of order `6` is a semidirect product of its commutator subgroup by its
abelianization. -/
example {G : Type*} [Group G] [Finite G] (hG : Nat.card G = 6) :
    ∃ φ : (G ⧸ commutator G) →* MulAut (commutator G),
      Nonempty (G ≃* commutator G ⋊[φ] (G ⧸ commutator G)) :=
  have h6 : Squarefree (2 * 3) :=
    (Nat.squarefree_mul (by norm_num)).2 ⟨Nat.prime_two.squarefree, Nat.prime_three.squarefree⟩
  (squarefree_card_semidirect_cyclic (hG ▸ h6)).2.2.2.2.2
