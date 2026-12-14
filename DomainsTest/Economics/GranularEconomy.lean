/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.GranularEconomy
import Mathlib.Data.Fin.VecNotation
/-! Tests for the granular economy with comovement. -/

namespace Domains.Economics.GranularEconomy.Tests

open Real

-- With one firm, TFP is `A^{1/b}`: the productivity multiplier `1/b` (the source's footnote 18).
example {ψ b A : ℝ} (hψ : 1 < ψ) (hA : 0 < A) : tfp ψ b ![A] = A ^ (1 / b) := by
  have hψ' : ψ - 1 ≠ 0 := by linarith
  rw [tfp, Fin.sum_univ_one, Matrix.cons_val_zero, ← rpow_mul hA.le]
  congr 1
  field_simp

-- Firm output has constant returns to scale in labor, capital and intermediate inputs.
example {α b A L K X t : ℝ} (hL : 0 ≤ L) (hK : 0 ≤ K) (hX : 0 ≤ X) (ht : 0 ≤ t) :
    firmOutput α b A (t * L) (t * K) (t * X) = t * firmOutput α b A L K X := by
  simp only [firmOutput]
  rw [mul_rpow ht hL, mul_rpow ht hK, mul_rpow ht hX]
  have h1 : t ^ α * L ^ α * (t ^ (1 - α) * K ^ (1 - α)) = t * (L ^ α * K ^ (1 - α)) := by
    rw [show t * (L ^ α * K ^ (1 - α)) = (t ^ α * t ^ (1 - α)) * (L ^ α * K ^ (1 - α)) by
      rw [← rpow_add' ht (by simp), add_sub_cancel, rpow_one]]
    ring
  rw [h1, mul_rpow ht (mul_nonneg (rpow_nonneg hL _) (rpow_nonneg hK _))]
  have h2 : t ^ b * t ^ (1 - b) = t := by rw [← rpow_add' ht (by simp), add_sub_cancel, rpow_one]
  calc A * (t ^ b * (L ^ α * K ^ (1 - α)) ^ b) * (t ^ (1 - b) * X ^ (1 - b)) /
        (b ^ b * (1 - b) ^ (1 - b))
      = (t ^ b * t ^ (1 - b)) * (A * (L ^ α * K ^ (1 - α)) ^ b * X ^ (1 - b) /
          (b ^ b * (1 - b) ^ (1 - b))) := by ring
    _ = t * (A * (L ^ α * K ^ (1 - α)) ^ b * X ^ (1 - b) / (b ^ b * (1 - b) ^ (1 - b))) := by
      rw [h2]

-- Euler's identity: with positive outputs, the sales `p_i Q_i` sum to gross output.
example {N : ℕ} [NeZero N] (ψ : ℝ) (Q : Fin N → ℝ) (hQ : ∀ i, 0 < Q i) :
    ∑ i, price ψ Q i * Q i = grossOutput ψ Q := by
  have hs : 0 < ∑ j, Q j ^ (1 / ψ) :=
    Finset.sum_pos (fun j _ => rpow_pos_of_pos (hQ j) _) Finset.univ_nonempty
  have hterm : ∀ i, price ψ Q i * Q i = (∑ j, Q j ^ (1 / ψ)) ^ (ψ - 1) * Q i ^ (1 / ψ) := by
    intro i
    rw [price, mul_assoc]
    congr 1
    conv_lhs => rhs; rw [← rpow_one (Q i)]
    rw [← rpow_add (hQ i), sub_add_cancel]
  simp only [hterm, ← Finset.mul_sum, grossOutput]
  have hp : (∑ j, Q j ^ (1 / ψ)) ^ ψ = (∑ j, Q j ^ (1 / ψ)) ^ ((ψ - 1) + 1) := by
    rw [sub_add_cancel]
  rw [hp, rpow_add hs, rpow_one]

end Domains.Economics.GranularEconomy.Tests
