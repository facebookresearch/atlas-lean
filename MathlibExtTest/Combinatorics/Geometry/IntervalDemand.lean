/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Geometry.IntervalDemand
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.NormNum

namespace MathlibExtTest.Combinatorics.Geometry

open MathlibExt.Combinatorics.Geometry Finset

private def leftEnd (i : ℕ) := if i = 0 then 0 else 1
private def demand (i : ℕ) := if i = 0 then 2 else 3

-- The singleton [0,0] needs two copies of 0. Every [1,n] for n ≥ 1 needs three hits,
-- with [1,1] forcing three copies of 1. The family has no finite upper endpoint bound.
example (N : ℕ) :
    (∃ p : Fin N → ℕ, ∀ i, demand i ≤ #{k | p k ∈ Set.Icc (leftEnd i) i}) ↔ 5 ≤ N := by
  have good (i : ℕ) : leftEnd i ≤ i := by unfold leftEnd; split <;> omega
  rw [exists_interval_piercing_iff leftEnd (fun i => i) demand N good]
  constructor
  · intro h
    have hd : (↑({0, 1} : Finset ℕ) : Set ℕ).PairwiseDisjoint
        (fun i => Set.Icc (leftEnd i) i) := by
      intro i hi j hj hij
      simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hi hj
      apply Set.disjoint_left.mpr
      intro a ha hb
      simp only [Set.mem_Icc, leftEnd] at ha hb
      split_ifs at ha hb <;> omega
    simpa [demand] using h {0, 1} hd
  · intro h s hs
    by_cases hex : ∃ i ∈ s, i ≠ 0
    · obtain ⟨i, hi, hi0⟩ := hex
      have sub : s ⊆ {0, i} := by
        intro j hj
        by_cases hj0 : j = 0
        · simp [hj0]
        have one (k : ℕ) (hk : k ≠ 0) : 1 ∈ Set.Icc (leftEnd k) k := by
          simp only [Set.mem_Icc, leftEnd, ite_eq_right hk]
          omega
        have eq : i = j := by
          by_contra hne
          exact Set.disjoint_left.mp (hs hi hj hne) (one i hi0) (one j hj0)
        simp [eq]
      calc
        _ ≤ ∑ j ∈ ({0, i} : Finset ℕ), demand j := sum_le_sum_of_subset sub
        _ = 5 := by simp [demand, hi0, Ne.symm hi0]
        _ ≤ N := h
    · have sub : s ⊆ {0} := by
        intro j hj
        exact mem_singleton.mpr (Classical.byContradiction fun hne => hex ⟨j, hj, hne⟩)
      exact (sum_le_sum_of_subset (f := demand) sub).trans (by simp [demand]; omega)

end MathlibExtTest.Combinatorics.Geometry
