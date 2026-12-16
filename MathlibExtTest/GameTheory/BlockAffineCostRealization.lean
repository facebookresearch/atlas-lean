/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.BlockAffineCostRealization
import Mathlib.Tactic.NormNum

/-!
# Tests for the realization of block-affine polynomials as expected costs

Two players `false` and `true` each choose `false` or `true`. Player `i`'s polynomial for the
action `a` is the other player's weight `X ⟨!i, a⟩` on the same action, so the realized game costs
a player `1` when the other player takes the same action and `0` otherwise.

* At weights with block sums `1`, even negative ones, the expected cost of an action is the other
  player's weight on it.
* Both players mixing `(1/2, 1/2)` is a totally mixed equilibrium, and weights `(1/4, 3/4)` for
  one player are the weights of none.
-/

open Convexity Finset MathlibExt.GameTheory.MixedNashExistence MvPolynomial

namespace MathlibExtTest.GameTheory.BlockAffineCostRealization

/-- Player `i`'s polynomial for the action `a`: the other player's weight on `a`. -/
noncomputable def g (i a : Bool) : MvPolynomial (Σ _ : Bool, Bool) ℝ := X ⟨!i, a⟩

/-- The realized costs: `1` when the other player takes the same action, `0` otherwise. -/
noncomputable def c (i : Bool) (s : Bool → Bool) : ℝ := if s i = s (!i) then 1 else 0

theorem g_affine (i a : Bool) : ∀ m ∈ (g i a).support, ∀ j, ∑ b, m ⟨j, b⟩ ≤ 1 := by
  intro m hm j
  rw [g, support_X, Finset.mem_singleton] at hm
  subst hm
  simp only [Fintype.univ_bool, mem_singleton, Bool.true_eq_false, not_false_eq_true,
    sum_insert, sum_singleton, Finsupp.single_apply, Sigma.mk.inj_iff]
  cases i <;> cases a <;> cases j <;> simp

theorem g_own (i a : Bool) : ∀ v ∈ (g i a).vars, v.1 ≠ i := by
  intro v hv
  rw [g, vars_X, Finset.mem_singleton] at hv
  rw [hv]
  cases i <;> simp

theorem c_eq (i : Bool) (s : Bool → Bool) :
    c i s = eval (fun v => if v.2 = s v.1 then 1 else 0) (g i (s i)) := by
  simp [c, g]

/-- Weights `(-1, 2)` for player `true` (on `false` and `true`), and `(1/2, 1/2)` for player
`false`. -/
noncomputable def signed (j b : Bool) : ℝ := if j then (if b then 2 else -1) else 1 / 2

/-- Weights `(1/4, 3/4)` for player `true`, and `(1/2, 1/2)` for player `false`. -/
noncomputable def skewed (j b : Bool) : ℝ := if j then (if b then 3 / 4 else 1 / 4) else 1 / 2

-- At the signed weights, playing `true` costs player `false` the other player's weight `2`.
example : eval (fun v => signed v.1 v.2) (costPolynomial c false (some true)) = 2 := by
  rw [(eval_costPolynomial_some_eq_of_blockAffine g g_affine g_own c c_eq).1 signed
    (fun j => by cases j <;> norm_num [signed, Fintype.univ_bool]) false true]
  simp [g, signed]

-- Both players mixing `(1/2, 1/2)` is a totally mixed equilibrium.
example : ∃ σ : Bool → StdSimplex ℝ Bool,
    (∀ i a, (σ i).weights a = 1 / 2) ∧ IsTotallyMixedNash c σ := by
  have h := ((eval_costPolynomial_some_eq_of_blockAffine g g_affine g_own c c_eq).2
    (fun _ _ => 1 / 2)).2 ⟨fun _ _ => by norm_num,
      fun _ => by norm_num [Fintype.univ_bool], fun i a b => by simp [g]⟩
  exact h

-- At the skewed weights, player `false`'s two actions cost `1/4` and `3/4`, so they are not the
-- weights of a totally mixed equilibrium.
example : ¬ ∃ σ : Bool → StdSimplex ℝ Bool,
    (∀ i a, (σ i).weights a = skewed i a) ∧ IsTotallyMixedNash c σ := by
  rw [(eval_costPolynomial_some_eq_of_blockAffine g g_affine g_own c c_eq).2 skewed]
  rintro ⟨-, -, h⟩
  have := h false false true
  norm_num [g, skewed] at this

end MathlibExtTest.GameTheory.BlockAffineCostRealization
