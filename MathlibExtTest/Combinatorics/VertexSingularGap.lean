/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.VertexSingularGap
import Mathlib.Tactic

/-! # A directed three-cycle with double forward darts and single loops

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, §4.1, Theorem 4.9, p. 86. These finite examples distinguish
outgoing support from dart count, the common-successor walk from two forward steps, and
expansion through a half-set from a periodic walk with a surviving alternating sign. -/

open Finset Matrix MathlibExt.Combinatorics.VertexSingularGap

private def A (i j : Fin 3) : ℕ := if i = j then 1 else if j = i + 1 then 2 else 0
private lemma row (i : Fin 3) : ∑ j, A i j = 3 := by revert i; decide +kernel
private lemma col (j : Fin 3) : ∑ i, A i j = 3 := by revert j; decide +kernel

example : A 0 1 = 2 ∧ A 1 0 = 0 ∧ neighbors A {0} = {0, 1} := by decide +kernel

private lemma expand (S : Finset (Fin 3)) (hs : 2 * S.card ≤ Fintype.card (Fin 3)) :
    (1 + (1 : ℝ)) * S.card ≤ (neighbors A S).card := by
  have h : ∀ T : Finset (Fin 3), 2 * T.card ≤ 3 → 2 * T.card ≤ (neighbors A T).card := by
    decide +kernel
  exact_mod_cast h S (by simpa using hs)

example (x : Fin 3 → ℝ) (hx : ∑ i, x i = 0) : let y := x ᵥ* walk A 3
    Real.sqrt (y ⬝ᵥ y) ≤ (35 / 36) * Real.sqrt (x ⬝ᵥ x) := by
  have h := (singular_gap A (by decide : 0 < 3) row col zero_lt_one expand).2.2 x hx
  convert h using 1; norm_num

-- The cut has mass 4/9, whereas the generic conductance certificate gives 1/3.
example : let M := walk A 3
    (∑ u ∈ ({0} : Finset (Fin 3)), ∑ v ∈ ({0} : Finset (Fin 3))ᶜ, (M * Mᵀ) u v) = 4 / 9 := by
  have e := cut_identity A (by decide : 0 < 3) col {0}
  norm_num [Fin.sum_univ_three, A] at e
  simp only [sum_singleton]; linarith only [e]

example : let M := walk A 3
    (M * Mᵀ) 0 0 = 5 / 9 ∧ (M * M) 0 0 = 1 / 9 := by
  norm_num [walk, Matrix.mul_apply, Fin.sum_univ_three, A]

example : let x : Fin 3 → ℝ := ![1, -1, 0]; let y := x ᵥ* walk A 3
    x ⬝ᵥ x = 2 ∧ y ⬝ᵥ y = 2 / 3 := by
  norm_num [walk, A, dotProduct, Matrix.vecMul, Fin.sum_univ_three]

private def alternating (i j : Bool) : ℕ := if i = j then 0 else 3

example : neighbors alternating {false} = {true} := by decide +kernel

example : let x (i : Bool) : ℝ := if i ∈ ({false} : Finset Bool) then 1 else -1
    ∑ i, x i = 0 ∧ x ᵥ* walk alternating 3 = -x := by
  have h := parity alternating (D := 3) (by decide) (by decide +kernel) {false}
    (by decide +kernel) (by decide +kernel)
  exact h.2
