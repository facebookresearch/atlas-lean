/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeBLR
public import MathlibExt.InformationTheory.BinaryKrawtchouk
import Mathlib.Tactic.Ring

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

open MathlibExt.InformationTheory

/-- **Hamming-distance kernel for empirical low-degree prediction.** Estimate all Fourier
coefficients through degree $d$ from the same labeled examples and evaluate their truncated
expansion at a query. Its score is the average label weighted by $\sum_{j=0}^d K_j(h)$,
where $h$ is that example's Hamming distance from the query and $K_j$ is the binary
Krawtchouk polynomial for the input dimension. Thus the two scores give the same sign vote.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Exercise 3.41(b), p. 90, asks for a distance-weighted vote for the
shared-sample low-degree learner and a simplification of its weight. The Krawtchouk kernel and
the pre-sign score identity for arbitrary real labels and fixed samples are proved here. -/
theorem empirical_score_hamming_kernel {n d : ℕ} {I : Type*} [Fintype I]
    (examples : I → BoolCube n) (label : I → ℝ) (query : BoolCube n) :
    let coef := fun S => 𝔼 i, label i * cubeChi n S (examples i)
    let dist := fun i => (univ.filter (fun j : Fin n => examples i j ≠ query j)).card
    (∑ S : Finset (Fin n) with S.card ≤ d, coef S * cubeChi n S query) =
      𝔼 i, label i * ∑ k ∈ range (d+1), (((binaryKrawtchouk n k).eval (dist i : ℚ) : ℚ) : ℝ) := by
  classical
  intro coef dist
  let D (i : I) := univ.filter (fun j : Fin n => examples i j ≠ query j)
  have pair (i S) : cubeChi n S (examples i) * cubeChi n S query = (-1 : ℝ)^(S ∩ D i).card := by
    rw [cubeChi,cubeChi, ← prod_mul_distrib]
    have pt j : cubeVal (examples i j) * cubeVal (query j) = if j ∈ D i then -1 else 1 := by
      cases a : examples i j <;> cases b : query j <;> norm_num [D,a,b,cubeVal]
    simp only [pt,prod_ite_mem,prod_const]
  have level (i : I) (k : ℕ) : (∑ S ∈ (univ : Finset (Fin n)).powersetCard k,
      cubeChi n S (examples i) * cubeChi n S query) =
      (((binaryKrawtchouk n k).eval (dist i : ℚ) : ℚ) : ℝ) := by
    simp_rw [pair]; exact_mod_cast (eval_binaryKrawtchouk_eq_sum n k (D i)).symm
  have split (g : Finset (Fin n) → ℝ) : (∑ S : Finset (Fin n) with S.card ≤ d, g S) =
      ∑ k ∈ range (d+1), ∑ S ∈ (univ : Finset (Fin n)).powersetCard k, g S := by
    have maps (S : Finset (Fin n)) (h : S ∈ univ.filter (fun U : Finset (Fin n) => U.card ≤ d)) :
        S.card ∈ range (d+1) := mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp h).2)
    rw [← sum_fiberwise_of_maps_to maps g]
    apply sum_congr rfl; intro k hk; congr 1; ext S
    have le : k ≤ d := Nat.le_of_lt_succ (mem_range.mp hk)
    simp [mem_powersetCard]; omega
  simp only [coef,expect_mul, ← expect_sum_comm,mul_assoc]; apply expect_congr rfl; intro i _
  rw [← mul_sum,split]; simp_rw [level]

end BooleanCube
