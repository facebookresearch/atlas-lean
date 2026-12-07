/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Quandle
public import Mathlib.Dynamics.PeriodicPts.Defs

/-!
# Periods of the action of a shelf element

In a shelf, the action `k ◃ ·` of any element is an endomorphism (`k ◃ (a ◃ b) =
(k ◃ a) ◃ (k ◃ b)`). Hence if `a` is periodic for `k ◃ ·` with period `m` and `b` with period
`n`, then `a ◃ b` is periodic with period `lcm m n`, and its minimal period divides `lcm m n`.

## Main results

* `Shelf.minimalPeriod_act_act_dvd_lcm`: the divisibility.
-/

@[expose] public section

open scoped Quandles

namespace Shelf

/-- The iterates of the action of `k` distribute over the shelf operation. -/
private theorem iterate_act_act {α : Type*} [Shelf α] (k : α) (p : ℕ) (a b : α) :
    (k ◃ ·)^[p] (a ◃ b) = (k ◃ ·)^[p] a ◃ (k ◃ ·)^[p] b := by
  induction p generalizing a b with
  | zero => rfl
  | succ p ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      Function.iterate_succ_apply, self_distrib, ih]

/-- In a shelf, if `a` and `b` are periodic for `k ◃ ·` with periods `m` and `n`, then the minimal
period of `a ◃ b` under `k ◃ ·` divides `lcm m n`. -/
theorem minimalPeriod_act_act_dvd_lcm {α : Type*} [Shelf α] (k a b : α) {m n : ℕ}
    (ha : (k ◃ ·)^[m] a = a) (hb : (k ◃ ·)^[n] b = b) :
    Function.minimalPeriod (k ◃ ·) (a ◃ b) ∣ Nat.lcm m n := by
  have ha' : Function.IsPeriodicPt (k ◃ ·) (Nat.lcm m n) a :=
    (show Function.IsPeriodicPt (k ◃ ·) m a from ha).trans_dvd (Nat.dvd_lcm_left m n)
  have hb' : Function.IsPeriodicPt (k ◃ ·) (Nat.lcm m n) b :=
    (show Function.IsPeriodicPt (k ◃ ·) n b from hb).trans_dvd (Nat.dvd_lcm_right m n)
  refine Function.IsPeriodicPt.minimalPeriod_dvd ?_
  change (k ◃ ·)^[Nat.lcm m n] (a ◃ b) = a ◃ b
  rw [iterate_act_act, ha'.eq, hb'.eq]

end Shelf
