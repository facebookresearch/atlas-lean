/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.SeparatedFixedPoints
-- Reduce cycle factorization when enumerating the 24 permutations on four labels.
import all Mathlib.GroupTheory.Perm.Cycle.Factors

/-!
# Cancellation with two marked labels on four points

Among the eligible permutations with one excedance, two have two cycles and one has
three. Their signed weights cancel. The four permutations with two excedances and two
cycles supply the surviving monomial. Fixed points among the two marked labels are allowed.
-/

namespace MathlibExtTest.SeparatedFixedPoints

open MetaMathlibExt Equiv Finset Polynomial

private abbrev eligible (σ : Perm (Fin 4)) :=
  (∀ i : Fin 4, σ i = i → i.val < 2) ∧ FirstPointsInDistinctCycles 2 4 σ

private noncomputable abbrev count (e c : ℕ) :=
  (univ.filter fun σ : Perm (Fin 4) ↦ eligible σ ∧ excedanceCount 4 σ = e ∧
    cycleQuotientCount σ = c).card

example : count 1 2 = 2 ∧ count 1 3 = 1 ∧ count 2 2 = 4 ∧ (univ.filter eligible).card = 7 := by
  unfold count; simp_rw [cycleQuotientCount_eq]; decide

example : (∑ σ ∈ univ.filter eligible,
    (X : ℤ[X]) ^ excedanceCount 4 σ * (-2) ^ cycleQuotientCount σ) = 16 * X ^ 2 := by
  have h := fixedPointsPerm_excedance_cycle_sum_neg (X : ℤ[X]) 4 2 (by decide)
  norm_num [eligible] at h ⊢
  exact h

-- A weight unrelated to -s exercises the reusable recurrence through its public interface.
example (x q : ℤ[X]) : SeparatedFixedPoints.partialSum x q 1 1 3 =
    SeparatedFixedPoints.partialSum x q 1 0 3 - q * SeparatedFixedPoints.partialSum x q 1 0 2 :=
  SeparatedFixedPoints.partialSum_succ x q (by decide)

end MathlibExtTest.SeparatedFixedPoints
