/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Poset.PartitionLatticeMobius
import Mathlib.Tactic.Ring

open Finset IncidenceAlgebra Polynomial

attribute [local instance] Fintype.toLocallyFiniteOrder

open Classical in
example : mu ℤ (⊥ : Finpartition (univ : Finset (Fin 1))) ⊤ = 1 := by
  rw [Finpartition.mu_bot_top_univ 1 (by decide)]
  decide

open Classical in
example : mu ℤ (⊥ : Finpartition (univ : Finset (Fin 3))) ⊤ = 2 := by
  rw [Finpartition.mu_bot_top_univ 3 (by decide)]
  decide

open Classical in
example : mu ℤ (⊥ : Finpartition (univ : Finset (Fin 4))) ⊤ = -6 := by
  rw [Finpartition.mu_bot_top_univ 4 (by decide)]
  decide

-- The power of X records the number of blocks, not the rank in the lattice.
open Classical in
example : ∑ P : Finpartition (univ : Finset (Fin 3)), C (mu ℤ ⊥ P) * X ^ P.parts.card =
    X ^ 3 - 3 * X ^ 2 + 2 * X := by
  rw [Finpartition.sum_mu_bot_mul_X_pow_card_parts]
  norm_num [descPochhammer_succ_right]
  ring
