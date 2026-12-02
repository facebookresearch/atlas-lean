/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Polynomial.LocallyIntegerPolynomial

/-! # Tests for locally integer polynomial functions with small values on an infinite set -/

open MetaMathlibExt Polynomial Filter

private def nodes (n : ℕ) : Finset ℤ := Finset.Icc (-(n + 2 : ℤ)) (n + 2 : ℤ)

private noncomputable def truncation (n : ℕ) : ℤ[X] :=
  ∑ i ∈ Finset.range n, Lagrange.nodal (nodes i) id

private theorem nodes_mono : Monotone nodes := by
  intro m n h x hx
  simp only [nodes, Finset.mem_Icc] at hx ⊢
  omega

private theorem nodes_zero : nodes 0 = {-2, -1, 0, 1, 2} := by decide
private theorem nodes_one : nodes 1 = {-3, -2, -1, 0, 1, 2, 3} := by decide

-- At 3 the first product is 5·4·3·2·1, and every later product vanishes.
private theorem eval_at_three (n : ℕ) (hn : 1 ≤ n) : (truncation n).eval 3 = 120 := by
  have h := eval_sum_range_nodal_eq_of_mem nodes_mono id hn
    (x := 3) (by rw [nodes_one]; simp)
  change (truncation n).eval 3 = (truncation 1).eval 3 at h
  rw [h]
  norm_num [truncation, Finset.sum_range_one, Lagrange.eval_nodal, nodes_zero]

-- At 4 the next product now contributes 7!, so the sum is 720 + 5040.
private theorem eval_at_four : (truncation 4).eval 4 = 5760 := by
  have h := eval_sum_range_nodal_eq_of_mem nodes_mono id (m := 2) (n := 4) (by decide)
    (x := 4) (by norm_num [nodes])
  change (truncation 4).eval 4 = (truncation 2).eval 4 at h
  rw [h]
  norm_num [truncation, Finset.sum_range_succ, Lagrange.eval_nodal, nodes_zero, nodes_one]

private theorem eval_at_inner_node {x : ℤ} (hx : x ∈ nodes 0) (n : ℕ) :
    (truncation n).eval x = 0 := by
  have h := eval_sum_range_nodal_eq_of_mem nodes_mono id (Nat.zero_le n) hx
  simpa [truncation] using h

-- One integer polynomial interpolates across the two truncation boundaries.
example : ∃ p : ℤ[X], p.eval (-2) = 0 ∧ p.eval 0 = 0 ∧ p.eval 3 = 120 ∧ p.eval 4 = 5760 := by
  exact ⟨truncation 4, eval_at_inner_node (by rw [nodes_zero]; simp) _,
    eval_at_inner_node (by rw [nodes_zero]; simp) _, eval_at_three 4 (by decide), eval_at_four⟩

-- Five zeros would force a degree-at-most-four interpolant to vanish even at 3.
example : ¬ ∃ p : ℤ[X], p.natDegree ≤ 4 ∧
    (∀ x ∈ nodes 0, p.eval x = (truncation 3).eval x) ∧ p.eval 3 = 120 := by
  rintro ⟨p, hp, hnodes, hthree⟩
  have hz := eq_zero_of_natDegree_lt_card_of_eval_eq_zero' p (nodes 0)
    (fun x hx => (hnodes x hx).trans (eval_at_inner_node hx _)) (by
      rw [nodes_zero]
      simpa using Nat.lt_succ_of_le hp)
  simp [hz] at hthree

-- The growth estimate is strict at both sample points for the exponent 7.
example : |(((truncation 3).eval 3 : ℤ) : ℝ)| < (3 : ℝ) ^ (7 : ℝ) ∧
    |(((truncation 4).eval 4 : ℤ) : ℝ)| < (4 : ℝ) ^ (7 : ℝ) := by
  rw [eval_at_three 3 (by decide), eval_at_four]
  norm_num [Real.rpow_ofNat]

example : ∃ f : lipSubring (Set.univ : Set ℤ), f ∉ (polynomialToLIP Set.univ).range ∧
    ∃ S : Set ℤ, S.Infinite ∧ ∀ x ∈ S,
      |(((f : ↥(Set.univ : Set ℤ) → ℤ) ⟨x, Set.mem_univ x⟩ : ℤ) : ℝ)| <
        |(x : ℝ)| ^ (x.natAbs : ℝ) :=
  exists_lip_univ_not_polynomial_lt_rpow (fun n => (n : ℝ)) tendsto_natCast_atTop_atTop
