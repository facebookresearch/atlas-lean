/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.TestSeedCoverageBound
import Mathlib.Tactic.NormNum

open StatMech.OSSS.DecisionTree Finset
open scoped BigOperators

open StatMech.OSSS

example (T : Bool → DecisionTree (Fin 8)) (z : Fin 8 → Bool) (yes : ∀ r, (T r).eval z=true)
    (small : ∀ r, ((T r).queried z).card ≤ 1) :
    ∃ x : Fin 8 → Bool, (∀ r, (T r).eval x=true) ∧ 1 < (univ.filter fun i => x i ≠ z i).card := by
  obtain ⟨x,hx,far⟩ := test_seed_coverage_bound (d := 1) T z yes small {z} (by
    simp only [card_singleton,Fintype.card_bool,one_mul]; decide)
  exact ⟨x,hx,far z (mem_singleton_self _)⟩
