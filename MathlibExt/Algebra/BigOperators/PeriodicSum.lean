/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Periodic

/-!
# Sums of a periodic sequence over a shifted period

For a `p`-periodic sequence `f : ℕ → M` with values in an additive commutative monoid, the sum
of `f (t + k)` over `t < p` does not depend on the shift `k`: every window of `p` consecutive
indices covers one period.

## Main results

* `Function.Periodic.sum_range_add`: `∑ t ∈ range p, f (t + k) = ∑ t ∈ range p, f t`.
-/

@[expose] public section

open Finset

/-- **Shifted sums over a period of a periodic sequence.** If `f : ℕ → M`, with values in an
additive commutative monoid, satisfies `f (t + p) = f t` for every `t`, then
`∑ t ∈ range p, f (t + k) = ∑ t ∈ range p, f t` for every `k`.

Source: derived here. -/
theorem Function.Periodic.sum_range_add {M : Type*} [AddCommMonoid M] {f : ℕ → M} {p : ℕ}
    (hf : Function.Periodic f p) (k : ℕ) :
    ∑ t ∈ range p, f (t + k) = ∑ t ∈ range p, f t := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← ih]
    rcases Nat.eq_zero_or_pos p with hp | hp
    · subst hp
      simp
    · obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
      rw [sum_range_succ (fun t => f (t + (k + 1))), sum_range_succ' (fun t => f (t + k))]
      have h0 : f (q + (k + 1)) = f (0 + k) := by
        rw [show q + (k + 1) = k + (q + 1) by omega, hf k, zero_add]
      rw [h0]
      congr 1
      exact sum_congr rfl fun t _ => by rw [show t + (k + 1) = t + 1 + k by omega]
