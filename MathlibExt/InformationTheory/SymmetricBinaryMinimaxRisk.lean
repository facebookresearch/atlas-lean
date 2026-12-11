/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace InformationTheory
open Finset

/-- **Exact minimax squared risk for a symmetric pair of finite experiments.**
The unknown parameter is $-1$ or $+1$. Its two observation laws $p,q$ are exchanged by a
permutation of the finite sample space. The posterior mean for the fair prior equalizes the
two risks. Its minimax risk is twice the sum of $p_xq_x/(p_x+q_x)$ on the union of the
supports. For every real-valued estimate the increase in average risk is exactly its
mean square displacement from this posterior mean under the mixture of the two laws.
Null cells contribute zero. Normalization is not needed for the weighted identities.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §31.1, Theorem 31.1, pp. 594–595, bounds minimax risk using a two-point
experiment and total variation. The exact harmonic-overlap value, equalizer and excess-risk
identity for symmetric finite experiments under quadratic loss are proved here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem symmetric_binary_minimax_risk {X : Type*} [Fintype X] (p q : X → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x) (τ : X ≃ X)
    (h₁ : ∀ x, p (τ x) = q x) (h₂ : ∀ x, q (τ x) = p x) :
    let m := fun x => (q x - p x) / (p x + q x)
    let A := fun t : X → ℝ => ∑ x, p x * (t x + 1) ^ 2
    let B := fun t : X → ℝ => ∑ x, q x * (t x - 1) ^ 2
    let V := 2 * ∑ x, p x * q x / (p x + q x)
    A m = V ∧ B m = V ∧ IsLeast (Set.range fun t => max (A t) (B t)) V ∧
      ∀ t, (A t + B t) / 2 = V + (∑ x, (p x + q x) * (t x - m x)^2) / 2 := by
  intro m A B V
  have id (x : X) (t : ℝ) :
      p x * (t + 1)^2 + q x * (t - 1)^2 = 4 * (p x * q x / (p x + q x)) +
        (p x + q x) * (t - m x)^2 := by
    by_cases h : p x + q x = 0
    · have pz : p x = 0 := by linarith [hp x, hq x]
      have qz : q x = 0 := by linarith
      simp [m, pz, qz]
    · dsimp only [m]; field_simp [h]; ring
  have excess (t : X → ℝ) : (A t + B t)/2 = V + (∑ x, (p x + q x)*(t x - m x)^2)/2 := by
    dsimp only [A, B, V]; rw [← sum_add_distrib]; simp_rw [id]
    rw [sum_add_distrib, ← mul_sum]; ring
  have mirror (x : X) : m (τ x) = -m x := by
    simp only [m, h₁, h₂]; rw [add_comm (q x), ← neg_div, neg_sub]
  have eq : A m = B m := by
    dsimp only [A, B]; rw [← τ.sum_comp (fun x => p x*(m x + 1)^2)]
    apply sum_congr rfl; intro x _; rw [h₁, mirror]; ring
  have val := excess m
  simp only [sub_self, zero_pow (by decide : (2:ℕ) ≠ 0), mul_zero, sum_const_zero,
    zero_div, add_zero] at val
  have a : A m = V := by linarith only [eq, val]
  have b := eq.symm.trans a
  refine ⟨a, b, ⟨⟨m, by change max (A m) (B m) = V; rw [a,b,max_self]⟩, ?_⟩, excess⟩
  rintro _ ⟨t, rfl⟩
  change V ≤ max (A t) (B t)
  have pos := sum_nonneg (s := univ) fun x _ =>
    mul_nonneg (add_nonneg (hp x) (hq x)) (sq_nonneg (t x - m x))
  have c := excess t
  linarith only [pos, c, le_max_left (A t) (B t), le_max_right (A t) (B t)]

end InformationTheory
