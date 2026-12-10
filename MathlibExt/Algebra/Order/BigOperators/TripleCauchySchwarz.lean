/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Star.Real

/-!
# A three-function Cauchy–Schwarz inequality

For real functions `f : α → β → ℝ`, `g : α → γ → ℝ`, `h : β → γ → ℝ` on finite types,
`(∑ a b c, f a b * g a c * h b c) ^ 2 ≤ (∑ f ^ 2) * (∑ g ^ 2) * (∑ h ^ 2)`.
This is two applications of the Cauchy–Schwarz inequality `sum_mul_sq_le_sq_mul_sq`.

## Main results

* `Finset.sum_sum_sum_mul_mul_sq_le`
-/

@[expose] public section

namespace Finset

/-- `(∑ a, ∑ b, ∑ c, f a b * g a c * h b c) ^ 2 ≤
(∑ a, ∑ b, f a b ^ 2) * (∑ a, ∑ c, g a c ^ 2) * (∑ b, ∑ c, h b c ^ 2)`. -/
theorem sum_sum_sum_mul_mul_sq_le {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (f : α → β → ℝ) (g : α → γ → ℝ) (h : β → γ → ℝ) :
    (∑ a : α, ∑ b : β, ∑ c : γ, f a b * g a c * h b c) ^ 2 ≤
    (∑ a : α, ∑ b : β, (f a b) ^ 2) * (∑ a : α, ∑ c : γ, (g a c) ^ 2) *
    (∑ b : β, ∑ c : γ, (h b c) ^ 2) := by
  have step1 : ∑ a : α, ∑ b : β, ∑ c : γ, f a b * g a c * h b c =
    ∑ b : β, ∑ c : γ, h b c * (∑ a : α, f a b * g a c) := by
    rw [Finset.sum_comm]
    congr 1; ext b
    rw [Finset.sum_comm]
    congr 1; ext c
    rw [Finset.mul_sum]
    congr 1; ext a; ring
  rw [step1]
  have step2 : (∑ b : β, ∑ c : γ, h b c * (∑ a : α, f a b * g a c)) ^ 2 ≤
    (∑ b : β, ∑ c : γ, (h b c) ^ 2) *
    (∑ b : β, ∑ c : γ, (∑ a : α, f a b * g a c) ^ 2) := by
    rw [← Fintype.sum_prod_type' (fun b c => h b c * (∑ a : α, f a b * g a c)),
        ← Fintype.sum_prod_type' (fun b c => (h b c) ^ 2),
        ← Fintype.sum_prod_type' (fun b c => (∑ a : α, f a b * g a c) ^ 2)]
    exact sum_mul_sq_le_sq_mul_sq Finset.univ _ _
  have step3 : ∑ b : β, ∑ c : γ, (∑ a : α, f a b * g a c) ^ 2 ≤
    (∑ a : α, ∑ b : β, (f a b) ^ 2) * (∑ a : α, ∑ c : γ, (g a c) ^ 2) := by
    have pointwise : ∀ b c, (∑ a : α, f a b * g a c) ^ 2 ≤
      (∑ a : α, (f a b) ^ 2) * (∑ a : α, (g a c) ^ 2) :=
      fun b c => sum_mul_sq_le_sq_mul_sq _ _ _
    calc ∑ b : β, ∑ c : γ, (∑ a : α, f a b * g a c) ^ 2
        ≤ ∑ b : β, ∑ c : γ, (∑ a : α, (f a b) ^ 2) * (∑ a : α, (g a c) ^ 2) := by
          gcongr with b _ c _; exact pointwise b c
      _ = (∑ b : β, ∑ a : α, (f a b) ^ 2) * (∑ c : γ, ∑ a : α, (g a c) ^ 2) := by
          simp_rw [← Finset.mul_sum]
          rw [← Finset.sum_mul]
      _ = (∑ a : α, ∑ b : β, (f a b) ^ 2) * (∑ a : α, ∑ c : γ, (g a c) ^ 2) := by
          congr 1 <;> rw [Finset.sum_comm]
  calc (∑ b : β, ∑ c : γ, h b c * (∑ a : α, f a b * g a c)) ^ 2
      ≤ (∑ b : β, ∑ c : γ, (h b c) ^ 2) *
        (∑ b : β, ∑ c : γ, (∑ a : α, f a b * g a c) ^ 2) := step2
    _ ≤ (∑ b : β, ∑ c : γ, (h b c) ^ 2) *
        ((∑ a : α, ∑ b : β, (f a b) ^ 2) * (∑ a : α, ∑ c : γ, (g a c) ^ 2)) := by
        gcongr
    _ = (∑ a : α, ∑ b : β, (f a b) ^ 2) * (∑ a : α, ∑ c : γ, (g a c) ^ 2) *
        (∑ b : β, ∑ c : γ, (h b c) ^ 2) := by ring

end Finset
