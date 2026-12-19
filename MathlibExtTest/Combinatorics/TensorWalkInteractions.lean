/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.TensorWalkInteractions
import Mathlib.Tactic

/-! # A rotating three-state mode and a negative binary mode

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, §4.3.2.2, Lemma 4.33, p. 107, gives the full product bound.
The nonsymmetric noisy cycle and sign-reversing binary factor below give a one-step
norm ratio $1/6$ on the displayed interaction versus $1/2$ on the binary-only sign. -/

open Finset Matrix MathlibExt.Combinatorics.TensorInteraction
open scoped Kronecker

private def nextBit : Fin 3 → Fin 3 := ![1, 2, 0]
private noncomputable def P : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j ↦ if nextBit i = j then 5 / 9 else 2 / 9
private noncomputable def Q : Matrix Bool Bool ℝ := fun i j ↦ if i = j then 1 / 4 else 3 / 4
private def g : Fin 3 → ℝ := ![1, -1, 0]
private def s (j : Bool) : ℝ := if j then 1 else -1
private def z (p : Fin 3 × Bool) : ℝ := g p.1 * s p.2

private lemma pds : P ∈ doublyStochastic ℝ (Fin 3) := by
  rw [mem_doublyStochastic_iff_sum]; refine ⟨?_, ?_, ?_⟩
  · intro i j; unfold P; split <;> norm_num
  all_goals intro i; fin_cases i <;> norm_num [P, Fin.sum_univ_three, nextBit]

private lemma qds : Q ∈ doublyStochastic ℝ Bool := by
  rw [mem_doublyStochastic_iff_sum]; refine ⟨?_, ?_, ?_⟩
  · intro i j; unfold Q; split <;> norm_num
  all_goals intro i; cases i <;> norm_num [Q]

example : P 0 1 ≠ P 1 0 := by norm_num [P, nextBit]

example : Mixed z := by
  constructor
  · intro i; simp [z, s]
  · intro j; simp [z, g, Fin.sum_univ_three]

private lemma moved (i : Fin 3) (j : Bool) :
    ((P ⊗ₖ Q) *ᵥ z) (i, j) = -(1 / 6) * g (nextBit i) * s j := by
  fin_cases i <;> cases j <;>
    norm_num [P, Q, z, s, g, mulVec, dotProduct, Fintype.sum_prod_type,
      Fin.sum_univ_three, nextBit]

example : energy z = 4 ∧ energy ((P ⊗ₖ Q) *ᵥ z) = 1 / 9 := by
  norm_num [energy, Fintype.sum_prod_type, Fin.sum_univ_three, moved, z, g, s, nextBit]

example : (P ⊗ₖ Q) *ᵥ (fun p ↦ s p.2) = fun p ↦ -(1 / 2) * s p.2 := by
  funext ⟨i, j⟩; fin_cases i <;> cases j <;>
    norm_num [mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three, P, Q, s, nextBit]

example : factor (P ⊗ₖ Q) = max (factor P) (factor Q) := sharp_factor P Q pds qds

example : parts z = (0, 0, z) := by
  ext <;> simp [parts, z, s, g, Fin.sum_univ_three]
