/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Dynamics.SparseDetailedBalance
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-! # Sparse detailed balance: an even split and an indivisible load -/

namespace DomainsTest.Biology.Dynamics.SparseDetailedBalance

open Domains.Biology.Dynamics.BalancedRealizationLP Finset

example : ∃ (u v : Fin 2 → Fin 2 ⊕ Bool) (r : Fin 2 → ℝ), (∀ i, 0 ≤ r i) ∧
    pairCoefficients (supplyExponents 2) u v r = supplyDemand (fun _ => 3) := by
  apply (partition_iff_sparse_detailed (fun _ => 3) (by simp)).mp
  exact ⟨{0}, by norm_num [Fin.sum_univ_two]⟩

example : ¬∃ (u v : Fin 1 → Fin 1 ⊕ Bool) (r : Fin 1 → ℝ), (∀ i, 0 ≤ r i) ∧
    pairCoefficients (supplyExponents 1) u v r = supplyDemand (fun _ => 1) := by
  rw [← partition_iff_sparse_detailed _ (by simp)]
  rintro ⟨s, hs⟩
  simp at hs

end DomainsTest.Biology.Dynamics.SparseDetailedBalance
