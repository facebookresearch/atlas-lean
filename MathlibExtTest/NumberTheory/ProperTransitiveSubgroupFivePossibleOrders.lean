/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ProperTransitiveSubgroupFivePossibleOrders

open MetaMathlibExt Equiv MulAction

example (H : Subgroup (Perm (Fin 5))) (h : H ≠ ⊤) [IsPretransitive H (Fin 5)] :
    Nat.card H ≠ 15 := by
  intro E; have T := proper_transitive_subgroup_five_possible_orders H h
  rw [E] at T; exact (by decide : 15 ∉ ({5,10,20,60} : Finset ℕ)) T
