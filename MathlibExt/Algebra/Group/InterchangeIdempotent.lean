/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Init

/-!
# Commutative operations satisfying the interchange law agree on idempotents

Let `∘₁`, `∘₂` be commutative binary operations on `S` satisfying the interchange law
`(a ∘₁ b) ∘₂ (c ∘₁ d) = (a ∘₂ c) ∘₁ (b ∘₂ d)`. If `a` and `b` are idempotent for both operations, then
`a ∘₁ b = a ∘₂ b` (a unit-free Eckmann–Hilton-type argument).

## Main declarations

* `op_eq_op_of_interchange_of_idempotent`
-/

@[expose] public section

/-- For commutative `op1`, `op2` with `op2 (op1 a b) (op1 c d) = op1 (op2 a c) (op2 b d)`, and `a`, `b`
idempotent for both, `op1 a b = op2 a b`. -/
theorem op_eq_op_of_interchange_of_idempotent {S : Type*} (op1 op2 : S → S → S)
    (comm1 : ∀ a b, op1 a b = op1 b a)
    (comm2 : ∀ a b, op2 a b = op2 b a)
    (interchange : ∀ a b c d, op2 (op1 a b) (op1 c d) = op1 (op2 a c) (op2 b d))
    (a b : S)
    (ha1 : op1 a a = a) (hb1 : op1 b b = b)
    (ha2 : op2 a a = a) (hb2 : op2 b b = b) :
    op1 a b = op2 a b := by
  have h1 : op2 (op1 a b) (op1 a b) = op1 a b := by
    rw [interchange a b a b, ha2, hb2]
  have h2 : op1 (op2 a b) (op2 a b) = op2 a b := by
    have h := interchange a a b b
    rw [ha1, hb1] at h
    exact h.symm
  calc op1 a b
      = op2 (op1 a b) (op1 a b) := h1.symm
    _ = op2 (op1 a b) (op1 b a) := by rw [comm1 a b]
    _ = op1 (op2 a b) (op2 b a) := interchange a b b a
    _ = op1 (op2 a b) (op2 a b) := by rw [comm2 b a]
    _ = op2 a b := h2
