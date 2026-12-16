/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Independence of a positive joint distribution via cross ratios

A positive joint probability table `π a b` on a finite product is the product of its marginals
if and only if all its `2 × 2` cross ratios are `1`: `π a b * π c d = π a d * π c b` for all
`a`, `b`, `c`, `d`.

## Main results

* `forall_mul_eq_mul_iff_eq_marginal_mul_marginal`
-/

@[expose] public section

open Finset

/-- For a positive table `π` on `α × β` summing to `1`, `π a b * π c d = π a d * π c b` for all
indices if and only if `π a b = (∑ b', π a b') * (∑ a', π a' b)` for all `a`, `b`. -/
theorem forall_mul_eq_mul_iff_eq_marginal_mul_marginal {α β : Type*} [Fintype α] [Fintype β]
    [Nonempty α] [Nonempty β]
    (π : α → β → ℝ)
    (hpos : ∀ a b, 0 < π a b)
    (hsum : (∑ a, ∑ b, π a b) = 1) :
    (∀ a c b d, π a b * π c d = π a d * π c b) ↔
      (∀ a b, π a b = (∑ b', π a b') * (∑ a', π a' b)) := by
  constructor
  · intro hlogMonge
    have hne : ∀ a b, π a b ≠ 0 := fun a b => ne_of_gt (hpos a b)
    obtain ⟨a₀⟩ : Nonempty α := inferInstance
    obtain ⟨b₀⟩ : Nonempty β := inferInstance
    have h0 : π a₀ b₀ ≠ 0 := hne a₀ b₀
    have hfactor : ∀ a b, π a b = π a b₀ * π a₀ b / π a₀ b₀ := by
      intro a b
      have h := hlogMonge a a₀ b b₀
      field_simp
      linarith
    have hrow : ∀ a, ∑ b', π a b' = (π a b₀ / π a₀ b₀) * ∑ b', π a₀ b' := by
      intro a
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b' _
      rw [hfactor a b']
      ring
    have hcol : ∀ b, ∑ a', π a' b = (π a₀ b / π a₀ b₀) * ∑ a', π a' b₀ := by
      intro b
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a' _
      rw [hfactor a' b]
      ring
    have hkey : (∑ a', π a' b₀) * (∑ b', π a₀ b') = π a₀ b₀ := by
      have heq : ∀ a, ∑ b, π a b = π a b₀ / π a₀ b₀ * (∑ b, π a₀ b) := by
        intro a; exact hrow a
      have hsub : (∑ a, π a b₀) * (∑ b, π a₀ b) = π a₀ b₀ := by
        have h1 : (∑ a, ∑ b, π a b) = (∑ a, π a b₀) / π a₀ b₀ * ∑ b, π a₀ b := by
          conv_lhs => arg 2; ext a; rw [heq a]
          rw [← Finset.sum_mul]
          congr 1
          rw [← Finset.sum_div]
        rw [hsum, div_mul_eq_mul_div, eq_comm, div_eq_iff h0] at h1
        linarith
      linarith
    intro a b
    rw [hrow a, hcol b]
    rw [hfactor a b]
    have hk := hkey
    field_simp
    nlinarith [mul_comm (∑ b' : β, π a₀ b') (∑ a' : α, π a' b₀), hk,
               mul_pos (hpos a b₀) (hpos a₀ b)]
  · intro hfact a c b d
    rw [hfact a b, hfact c d, hfact a d, hfact c b]
    ring
