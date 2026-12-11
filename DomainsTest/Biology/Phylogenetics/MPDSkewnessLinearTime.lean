/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.MPDSkewnessLinearTime
import Mathlib.Tactic.NormNum

/-! # Sampling and triangle contributions on three tips -/

@[expose] public section

namespace DomainsTest.Biology.Phylogenetics.MPDMoments

open Domains.Biology.Phylogenetics.MPDMoments
open scoped BigOperators

-- Sampling two tips out of three includes a specified pair with probability 1/3, but
-- cannot contain a triple of distinct tips.
example : inclusionWeight 3 2 2 = 1 / 3 ∧ inclusionWeight 3 2 3 = 0 := by
  norm_num [inclusionWeight, Nat.choose]

-- On a star with pendant lengths 1, 2, 3 the three pair distances are 3, 4, 5.
private def length (i : Fin 3) : ℕ := i.val + 1

private def dist (i j : Fin 3) : ℕ := if i = j then 0 else length i + length j

-- Six ordered permutations contribute to the triangle class. Equation (17)'s edge sum
-- counts three choices of the distinguished pair; it is three times the triangle product.
example :
    (∑ u : Fin 3, ∑ v : Fin 3, ∑ x : Fin 3, dist u v * dist u x * dist x v) / 6 = 60 ∧
    (∑ e : Fin 3, length e * ∑ v ∈ Finset.univ.erase e,
      ∑ x ∈ (Finset.univ.erase e).erase v, dist e x * dist x v) = 180 := by decide

-- Four tips allow a triangle to be sampled with positive probability while the variance
-- of MPD is nonzero. A triangle still has three choices of distinguished pair.
example :
    let w := fun i : Fin 4 => i.val + 1
    let d := fun i j : Fin 4 => if i = j then 0 else w i + w j
    (∑ u : Fin 4, ∑ v : Fin 4, ∑ x : Fin 4, d u v * d u x * d x v) / 6 = 500 ∧
    (∑ e : Fin 4, w e * ∑ v ∈ Finset.univ.erase e,
      ∑ x ∈ (Finset.univ.erase e).erase v, d e x * d x v) = 1500 := by decide

-- Class F in the source consists of three distinct edges forming a path on four tips.
-- On the same four-tip star, direct path enumeration and the aggregate display for F
-- differ even when the correct (unoriented) triangle sum is inserted.
example :
    let w := fun i : Fin 4 => i.val + 1
    let d := fun i j : Fin 4 => if i = j then 0 else w i + w j
    let tc := fun i => ∑ j : Fin 4, d i j
    let sumPairs := fun (f : Fin 4 → Fin 4 → ℕ) =>
      (∑ i : Fin 4, ∑ j ∈ Finset.univ.erase i, f i j) / 2
    (∑ u : Fin 4, ∑ v ∈ Finset.univ.erase u, ∑ x ∈ (Finset.univ.erase u).erase v,
      ∑ y ∈ ((Finset.univ.erase u).erase v).erase x, d u v * d v x * d x y) / 2 = 1400 ∧
    sumPairs (fun i j => d i j * tc i * tc j) - sumPairs (fun i j => d i j ^ 3) -
      3 * 500 = 4600 := by decide

-- Check the sample statistic itself, not just the combinatorial coefficient.
example : meanPairwiseDistance
    (Sym2.lift ⟨fun i j : Fin 3 => ((length i + length j : ℕ) : ℝ),
      fun i j => congrArg (fun n : ℕ => (n : ℝ)) (Nat.add_comm (length i) (length j))⟩) {0, 2} = 4 := by
  have h : tipPairs ({0, 2} : Finset (Fin 3)) = {s(0, 2)} := by decide
  rw [meanPairwiseDistance, h, Finset.sum_singleton, Sym2.lift_mk]
  norm_num [length, Nat.choose]

-- Sampling the entire tip set gives a single observation, so even a nonconstant pair-cost
-- function cannot produce a defined skewness for that sample size.
example (d : Sym2 (Fin 3) → ℝ) : skewness Finset.univ d 3 = none := by
  have h : (Finset.univ : Finset (Fin 3)).powersetCard 3 = {Finset.univ} := by decide
  simp [skewness, h]

end DomainsTest.Biology.Phylogenetics.MPDMoments
