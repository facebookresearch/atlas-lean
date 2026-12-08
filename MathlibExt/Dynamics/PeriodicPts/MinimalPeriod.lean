/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Dynamics.PeriodicPts.Defs

/-!
# Minimal periods of points

The characterization is adapted from this repository's formalization of Annie S. Chen,
T. Alden Gassert and Katherine E. Stange, *Index divisibility in dynamical sequences and
cyclic orbits modulo p* (2016), [arXiv:1608.02177v1](https://arxiv.org/abs/1608.02177v1).
-/

namespace Function

/-- A positive number `p` is the minimal period of `x` if and only if the `p`th
iterate returns `x` to itself and no smaller positive iterate does. -/
public theorem minimalPeriod_eq_iff {α : Type*} {f : α → α} {x : α} {p : ℕ} (hp : 0 < p) :
    minimalPeriod f x = p ↔ IsPeriodicPt f p x ∧ ∀ n : ℕ, 0 < n → n < p → ¬ IsPeriodicPt f n x := by
  constructor
  · rintro rfl
    exact ⟨isPeriodicPt_minimalPeriod f x, fun _ hn hlt =>
      not_isPeriodicPt_of_pos_of_lt_minimalPeriod (Nat.ne_of_gt hn) hlt⟩
  · rintro ⟨hper, hmin⟩
    exact (hper.minimalPeriod_le hp).antisymm (le_of_not_gt fun hlt =>
      hmin _ (hper.minimalPeriod_pos hp) hlt (isPeriodicPt_minimalPeriod f x))

end Function
