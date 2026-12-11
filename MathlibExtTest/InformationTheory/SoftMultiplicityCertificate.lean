/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.SoftMultiplicityCertificate
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic

/-! # Orders two and one on a nonhorizontal graph

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.5, Problem 5.6(2), p. 162; these unequal-order examples and explicit quotient sizes test the graph-jet refinement here, not a construction attributed to the exercise.
-/

open Polynomial InformationTheory.GraphJets
private abbrev F := ZMod 3
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
private def x : Bool ↪ F := ⟨fun b ↦ if b then 1 else 0, by decide⟩
private def s : Bool → ℕ := fun b ↦ if b then 1 else 2
private lemma hr (i : Bool) : (X : F[X]).eval (x i) = x i := eval_X
private lemma first_col : divisor x s 1 = X := by simp [divisor, x, s]

-- For graph shift R=X the diagonal generators are X²(X−1), X(Y−X), (Y−X)².
example : divisor x s 0 = X ^ 2 * (X - 1) ∧ divisor x s 2 = 1 := by
  simp [divisor, x, s, mul_comm]
example : Vanishes x x s (C X * (X - C (X : F[X]))) := by
  rw [membership x x s X hr]; intro j
  simp only [taylor_mul, taylor_C, taylor_X_sub_C]
  rw [show (C X * X : F[X][X]) = C X * X ^ 1 by simp, coeff_C_mul_X_pow]
  split_ifs with h
  · subst j; rw [first_col]
  · exact dvd_zero _

-- Merely vanishing on the whole graph is insufficient for order two at zero.
example : ¬ Vanishes x x s (X - C (X : F[X])) := by
  rw [membership x x s X hr]; intro h; have H := h 1
  rw [first_col, taylor_X_sub_C, coeff_X_one] at H
  simp [X_dvd_iff] at H
example : Nat.card (F[X][X] ⧸ (graphIdeal x s X).restrictScalars F) = 81 := by
  rw [(dimension x s X).2 inferInstance]; norm_num [s, Fintype.sum_bool, Nat.card_eq_fintype_card,
    ZMod.card, Nat.choose]

-- R=X and R=X² agree at 0 and 1. The higher order at zero does not require these
-- two interpolants to agree in their first derivatives for ideal equality.
example : graphIdeal x s X = graphIdeal x s (X ^ 2) := by
  apply independent x x s hr; intro i; cases i <;> simp [x]

-- An order-zero graph leaves a one-element quotient, even for multiple abscissae.
example : Nat.card (F[X][X] ⧸ (graphIdeal x (fun _ ↦ 0) X).restrictScalars F) = 1 := by
  rw [(dimension x (fun _ ↦ 0) X).2 inferInstance]; simp
