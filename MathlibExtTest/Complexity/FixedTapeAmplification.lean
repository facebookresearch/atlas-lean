/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.FixedTapeAmplification
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Endpoint votes on a two-bit tape

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §4.5, Problem 4.6, p. 124; these lazy-graph, path-multiplicity and tie examples test the finite solution here. They are not examples printed in the exercise.
-/

open Complexity.FixedTape MathlibExt.Combinatorics Finset

private abbrev Tape := Fin 2 → Bool

-- Four hold ports and four refresh ports; the refresh operation swaps vertex and label tape.
private def lazyGraph : RotationMap Tape (Bool × Tape) where
  rot p := if p.2.1 then (p.2.2, true, p.1) else p
  rot_rot := by rintro ⟨x, flag, w⟩; cases flag <;> rfl

private lemma contracts : lazyGraph.IsWalkBound (1 / 2) := by
  refine ⟨by norm_num, fun f hf ↦ ?_⟩
  have hs : ∑ w, f w = 0 := by
    rw [Fintype.expect_eq_sum_div_card, div_eq_zero_iff] at hf
    exact hf.resolve_right (by norm_num [Fintype.card_fun])
  have step (x : Tape) : lazyGraph.normalizedWalk f x = f x / 2 := by
    simp only [RotationMap.normalizedWalk, Fintype.sum_prod_type, Fintype.sum_bool]
    simp [lazyGraph, hs, nsmul_eq_mul]; ring
  have sqf x : (lazyGraph.normalizedWalk f x)^2 = (1/2:ℝ)^2 * f x ^ 2 := by rw [step]; ring
  simp only [sqf, ← mul_expect, le_refl]

private def bad (x : Tape) := decide (x = fun _ ↦ false)

-- The bad singleton gets 5/8 of the one-step vote but only 28/64 after two steps.
example : (calls lazyGraph bad 1 (fun _ ↦ false)).count true = 5 ∧
    (calls lazyGraph bad 2 (fun _ ↦ false)).count true = 28 ∧
    ∀ x, vote lazyGraph bad 2 x = false ∧ vote lazyGraph (fun y ↦ !bad y) 2 x = true := by decide

-- The same tape-space calculation via the spectral theorem, without evaluating all starts.
example : error (vote lazyGraph bad 2) false ≤ 3 / 16 := by
  have h : error bad false = 1 / 4 := by
    rw [error, Fintype.expect_eq_sum_div_card, sum_boole]
    rw [show (univ.filter fun x ↦ bad x ≠ false).card = 1 by decide]; norm_num [Fintype.card_fun]
  have H := vote_error lazyGraph contracts bad false 2 (by rw [h]; norm_num)
  rw [h] at H; norm_num at H ⊢; exact H

-- This two-port graph produces an exact split; a tie is correct for false but wrong for true.
private def swapGraph : RotationMap Bool Bool where
  rot := Prod.swap
  rot_rot := fun _ ↦ rfl

example : ∀ x, (calls swapGraph id 1 x).count true = 1 ∧ vote swapGraph id 1 x = false ∧
    vote swapGraph id 0 x = x := by decide
