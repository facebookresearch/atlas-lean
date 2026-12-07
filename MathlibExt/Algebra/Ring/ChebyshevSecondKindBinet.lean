/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Binet formula for second-kind Chebyshev-type recurrences

Let `s₁ s₂ = 1` in a commutative ring and let `D` satisfy `D 0 = 1`, `D 1 = s₁ + s₂` and
`D (n + 2) = (s₁ + s₂) D (n + 1) - D n` (the second-kind Chebyshev/Dickson recurrence evaluated at
`s₁ + s₂`). Then `(s₁ - s₂) D n = s₁ ^ (n + 1) - s₂ ^ (n + 1)`. This is the second-kind analogue of
Mathlib's `Polynomial.dickson_one_one_eval_add_inv`.

## Main results

* `sub_mul_eq_pow_succ_sub_pow_succ_of_recurrence`
-/

@[expose] public section

/-- If `s₁ * s₂ = 1` and `D` satisfies `D 0 = 1`, `D 1 = s₁ + s₂`,
`D (n + 2) = (s₁ + s₂) * D (n + 1) - D n`, then `(s₁ - s₂) * D n = s₁ ^ (n + 1) - s₂ ^ (n + 1)`. -/
theorem sub_mul_eq_pow_succ_sub_pow_succ_of_recurrence {R : Type*} [CommRing R] (s₁ s₂ : R)
    (hprod : s₁ * s₂ = 1)
    (D : ℕ → R) (hD0 : D 0 = 1) (hD1 : D 1 = s₁ + s₂)
    (hrec : ∀ n, D (n + 2) = (s₁ + s₂) * D (n + 1) - D n) :
    ∀ n, (s₁ - s₂) * D n = s₁ ^ (n + 1) - s₂ ^ (n + 1) := by
  have paired : ∀ n, (s₁ - s₂) * D n = s₁ ^ (n + 1) - s₂ ^ (n + 1) ∧
                     (s₁ - s₂) * D (n + 1) = s₁ ^ (n + 2) - s₂ ^ (n + 2) := by
    intro n
    induction n with
    | zero =>
      constructor
      · rw [hD0]; ring
      · rw [hD1]; ring
    | succ k ih =>
      constructor
      · exact ih.2
      · have h : D (k + 2) = (s₁ + s₂) * D (k + 1) - D k := hrec k
        have lhs_eq : (s₁ - s₂) * D (k + 2) =
            (s₁ + s₂) * ((s₁ - s₂) * D (k + 1)) - (s₁ - s₂) * D k := by
          rw [h]; ring
        rw [show k + 1 + 1 = k + 2 from rfl]
        rw [lhs_eq, ih.2, ih.1]
        linear_combination (s₁ ^ (k + 1) - s₂ ^ (k + 1)) * hprod
  intro n
  exact (paired n).1
