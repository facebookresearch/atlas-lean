/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Percolation.RecursiveTreeRootCluster
import Mathlib.Tactic.NormNum

/-! # The root cluster on four vertices -/

noncomputable section
open Finset unitInterval
open MathlibExt.Probability.Percolation.RecursiveTreeRootCluster
namespace MathlibExtTest.RecursiveTreeRootCluster

private def half : I := ⟨1 / 2, by constructor <;> norm_num⟩
private def markedSize (h : History 3) := (univ.filter fun v ↦ member h v = true).card
private def count (k : ℕ) := (univ.filter fun h : History 3 ↦ size h = k).card
private lemma count_eq (k : ℕ) :
    count k = (univ.filter fun h : History 3 ↦ markedSize h = k).card := by
  unfold count
  apply congrArg Finset.card
  apply filter_congr; intro h _
  rw [size_eq_count]; rfl

-- Six parent tables and eight masks. Each Boolean ancestry computation below
-- has been proved equivalent to connectivity in the retained graph.
example : Fintype.card (History 3) = 48 := by decide +kernel
private lemma census : count 1 = 15 ∧ count 2 = 15 ∧ count 3 = 12 ∧ count 4 = 6 := by
  simp_rw [count_eq]; decide +kernel

private lemma atom (k : ℕ) :
    mean half (fun h : History 3 ↦ if size h = k then (1 : ℝ) else 0) = count k / 48 := by
  have w (h : History 3) : weight half h = 1 / 48 :=
    (half_weight h).trans (by norm_num [Nat.factorial])
  unfold mean; simp_rw [w]; rw [← mul_sum]; simp [count]; ring

example : mean half (fun h : History 3 ↦ if size h = 1 then (1 : ℝ) else 0) = 5 / 16 ∧
    mean half (fun h : History 3 ↦ if size h = 2 then (1 : ℝ) else 0) = 5 / 16 ∧
    mean half (fun h : History 3 ↦ if size h = 3 then (1 : ℝ) else 0) = 1 / 4 ∧
    mean half (fun h : History 3 ↦ if size h = 4 then (1 : ℝ) else 0) = 1 / 8 := by
  obtain ⟨a,b,c,d⟩ := census; simp_rw [atom]; norm_num [a,b,c,d]

example : mean half (fun h : History 3 ↦ (size h : ℝ)) = 35 / 16 := by
  have h := rising_moments 3 1 half
  simpa [Nat.ascFactorial_succ, Nat.factorial, prod_range_succ, half] using h.trans
    (by norm_num [Nat.factorial, prod_range_succ, half])

example : mean half (fun h : History 3 ↦ ((size h).ascFactorial 2 : ℝ)) = 8 :=
  (rising_moments 3 2 half).trans (by norm_num [Nat.factorial, prod_range_succ, half])

-- The variance of the size is sixteen times that of the fraction.
example : 16 * variance 3 half = 263 / 256 := by
  rw [variance_exact]; norm_num [prod_range_succ, half]

example : mean (0 : I) (fraction (n := 3)) = 1 / 4 ∧
    mean (1 : I) (fraction (n := 3)) = 1 := by
  rw [fraction_mean, fraction_mean]; norm_num [prod_range_succ]

end MathlibExtTest.RecursiveTreeRootCluster
