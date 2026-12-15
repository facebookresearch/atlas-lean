/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.ThreeLocusRankOrders
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Regression checks for three-locus rank orders

The binary rank order, in which the loci weigh `4, 2, 1`, is induced by the additive fitness with
effects `4, 2, 1`. Exchanging the ranks of `000` and `100` in it gives a rank order with sign
epistasis: replacing the first locus lowers the rank at `000` and raises it at `010`. So neither
predicate is empty or full. -/

namespace DomainsTest.Biology.PopulationGenetics.ThreeLocusRankOrders

open Domains.Biology.PopulationGenetics.ThreeLocusRankOrders
open scoped symmDiff

/-- The rank of a genotype in the binary order: locus `0` weighs `4`, locus `1` weighs `2` and
locus `2` weighs `1`. -/
def binaryRank (g : Finset (Fin 3)) : Fin 8 :=
  ⟨(if 0 ∈ g then 4 else 0) + (if 1 ∈ g then 2 else 0) + (if 2 ∈ g then 1 else 0), by
    split_ifs <;> omega⟩

/-- The genotype of a rank in the binary order. -/
def binaryGenotype (k : Fin 8) : Finset (Fin 3) :=
  Finset.univ.filter fun i : Fin 3 => (k.val / 2 ^ (2 - i.val)) % 2 = 1

/-- The binary rank order. -/
def binary : RankOrder where
  toFun := binaryRank
  invFun := binaryGenotype
  left_inv := by decide +kernel
  right_inv := by decide +kernel

/-- The binary rank order with the ranks of `000` and `100` exchanged. -/
def swapped : RankOrder := binary.trans (Equiv.swap 0 4)

example : swapped ∅ = 4 ∧ swapped {0} = 0 ∧ swapped {1} = 2 ∧ swapped {0, 1} = 6 := by
  decide +kernel

-- Replacing the first locus lowers the rank at `000` but raises it at `010`.
example : HasSignEpistasis swapped := by
  refine ⟨∅, {0}, {1}, by decide, by decide, by decide, ?_⟩
  have h1 : swapped ∅ = 4 := by decide +kernel
  have h2 : swapped (∅ ∆ {0}) = 0 := by decide +kernel
  have h3 : swapped (∅ ∆ {1}) = 2 := by decide +kernel
  have e4 : (∅ ∆ {0} ∆ {1} : Finset (Fin 3)) = {0, 1} := by
    ext x; fin_cases x <;> simp [Finset.mem_symmDiff]
  have h4 : swapped (∅ ∆ {0} ∆ {1}) = 6 := by rw [e4]; decide +kernel
  simp only [CubeRectangle.sideProduct, h1, h2, h3, h4]
  norm_num

-- The binary rank order is induced by the additive fitness with effects `4, 2, 1`.
example : IsAdditiveCompatible binary := by
  refine ⟨0, ![4, 2, 1], fun g h => ?_⟩
  have key : ∀ g : Finset (Fin 3),
      ∑ i ∈ g, (![4, 2, 1] : Fin 3 → ℝ) i = ((binary g : ℕ) : ℝ) := by
    intro g
    rw [← Finset.univ_inter g, ← Finset.sum_ite_mem, Fin.sum_univ_three]
    simp only [binary, Equiv.coe_fn_mk, binaryRank, Finset.univ_inter]
    split_ifs <;> norm_num
  simp only [zero_add, key, Nat.cast_lt, Fin.lt_def]

end DomainsTest.Biology.PopulationGenetics.ThreeLocusRankOrders
