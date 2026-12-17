/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.MPDSkewnessLinearTime
meta import Domains.Biology.Phylogenetics.MPDSkewnessLinearTime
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
      3 * 500 = 4600 ∧ sumPairs (fun i j => d i j ^ 2 * (tc i + tc j - 2*d i j)) = 3200 := by
  decide

-- Check the sample statistic itself, not just the combinatorial coefficient.
example : meanPairwiseDistance
    (Sym2.lift ⟨fun i j : Fin 3 => ((length i + length j : ℕ) : ℝ),
      fun i j => congrArg (fun n : ℕ => (n : ℝ)) (Nat.add_comm (length i) (length j))⟩)
      {0, 2} = 4 := by
  have h : tipPairs ({0, 2} : Finset (Fin 3)) = {s(0, 2)} := by decide
  rw [meanPairwiseDistance, h, Finset.sum_singleton, Sym2.lift_mk]
  norm_num [length, Nat.choose]

-- Sampling the entire tip set gives a single observation, so even a nonconstant pair-cost
-- function cannot produce a defined skewness for that sample size.
example (d : Sym2 (Fin 3) → ℝ) : skewness Finset.univ d 3 = none := by
  have h : (Finset.univ : Finset (Fin 3)).powersetCard 3 = {Finset.univ} := by decide
  simp [skewness, h]

open Domains.Biology.Phylogenetics.MPDMoments.TreeMoments

private def fourStar (W : Type*) [AddMonoidWithOne W] : Traversal (Fin 4) W :=
  .join (.join (.stem 1 (.tip 0)) (.stem 2 (.tip 1)))
    (.join (.stem 3 (.tip 2)) (.stem 4 (.tip 3)))

private theorem star_sep : Separated (fourStar ℝ) := by
  simp [fourStar, Separated, tipSet, Finset.disjoint_left]

-- Each three-tip sample contributes one of the total pair costs 12, 14, 16, 18.
-- This runs the table on integers without using an enumeration of the subsets.
set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
example : smallSampleMoments (fourStar ℤ) 3 = (4,60,920,14400) := by decide

-- The three-subset MPDs of this star are 4, 14/3, 16/3 and 6. Evaluate all three
-- rational outputs against those four observations, independent of the real-valued proof.
#guard rawMoment (fourStar ℚ) 3 1 == 5
#guard rawMoment (fourStar ℚ) 3 2 == 230/9
#guard rawMoment (fourStar ℚ) 3 3 == 400/3

-- The paired algorithm measures the field operations of the same numerical run. Each of the
-- seven table calls visits four tips, four stems and three joins: 2728 operations per pass.
#guard rawMomentProfile (fourStar ℚ) 3 1 == (5, 19486)
#guard rawMomentProfile (fourStar ℚ) 3 2 == (230/9, 19487)
#guard rawMomentProfile (fourStar ℚ) 3 3 == (400/3, 19488)
#guard exactSupportProfile 4 (fun k => (k : ℚ)) 0 == (0, 1)
#guard exactSupportProfile 4 (fun k => (k : ℚ)) 2 == (-1, 10)

-- The positive branch uses all three measured moments. On the zero-variance branch neither
-- the value nor the work of the delayed third computation can affect the result.
example : finishProfile (5, 19486) (230/9, 19487) (fun _ => (400/3, 19488)) =
    (some 0, 58477) := by norm_num [finishProfile, binaryStep, powerSteps]

example (third : Unit → ℝ × ℕ) : finishProfile (5, 19486) (25, 19487) third = (none, 38977) := by
  norm_num [finishProfile, binaryStep, powerSteps]

-- Independently enumerate the four actual subsets and the unordered pairs within each.
private def bruteFour (g : ℚ → ℚ) : ℚ :=
  (∑ A ∈ (Finset.univ : Finset (Fin 4)).powersetCard 3,
    g ((∑ i ∈ A, ∑ j ∈ A, if i < j then ((i.val+j.val+2 : ℕ) : ℚ) else 0) / 3)) / 4

#guard
  let μ := rawMoment (fourStar ℚ) 3 1
  let v := rawMoment (fourStar ℚ) 3 2 - μ^2
  let c := rawMoment (fourStar ℚ) 3 3 - 3*μ*v - μ^3
  let b := bruteFour id
  μ == b && v == 5/9 && v == bruteFour (fun x => (x-b)^2) &&
    c == 0 && c == bruteFour (fun x => (x-b)^3)

-- Test extrapolation beyond the six-row endpoint bound, with a nonzero third central moment.
-- Missing one of the eight leaves gives MPD 2(37-w)/7 for the omitted pendant length w.
private def eightStar : Traversal (Fin 8) ℚ :=
  .join (.join (.join (.stem 1 (.tip 0)) (.stem 2 (.tip 1)))
          (.join (.stem 3 (.tip 2)) (.stem 4 (.tip 3))))
    (.join (.join (.stem 5 (.tip 4)) (.stem 6 (.tip 5)))
          (.join (.stem 7 (.tip 6)) (.stem 9 (.tip 7))))

#guard rawMoment eightStar 7 1 == 37/4
#guard rawMoment eightStar 7 2 == 1205/14
#guard rawMoment eightStar 7 3 == 39469/49

-- The full recurrence, including its inversion of the endpoint classes and its variance
-- normalization, agrees with brute-force skewness on the positive-variance regression tree.
example : computedSkewness (fourStar ℝ) 3 =
    skewness (tipSet (fourStar ℝ)) (traversalCost (fourStar ℝ)) 3 :=
  computedSkewness_eq _ star_sep _ (by decide)

end DomainsTest.Biology.Phylogenetics.MPDMoments
