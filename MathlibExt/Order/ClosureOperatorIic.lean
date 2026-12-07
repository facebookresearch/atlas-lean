/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.Closure

/-!
# Restricting a closure operator to an initial interval

For a closure operator `C` on a meet-semilattice and an element `r`, the map `s ↦ C s ⊓ r` is a
closure operator on the interval `Set.Iic r`.

## Main results

* `ClosureOperator.exists_Iic_coe_eq_inf`
-/

@[expose] public section

namespace ClosureOperator

/-- For a closure operator `C` and `r`, there is a closure operator `D` on `Set.Iic r` with
`D s = C s ⊓ r` for all `s ≤ r`. -/
theorem exists_Iic_coe_eq_inf {α : Type*} [SemilatticeInf α]
    (C : ClosureOperator α) (r : α) :
    ∃ D : ClosureOperator (Set.Iic r),
      ∀ s : Set.Iic r, (D s : α) = C ↑s ⊓ r := by
  refine ⟨ClosureOperator.mk'
    (fun s => ⟨C ↑s ⊓ r, inf_le_right⟩)
    (fun a b hab => show C ↑a ⊓ r ≤ C ↑b ⊓ r from inf_le_inf_right r (C.monotone hab))
    (fun s => show (s : α) ≤ C ↑s ⊓ r from le_inf (C.le_closure ↑s) s.2)
    (fun s => show C (C ↑s ⊓ r) ⊓ r ≤ C ↑s ⊓ r from
      inf_le_inf_right r (le_trans (C.monotone inf_le_left) (C.idempotent ↑s).le)),
    fun s => rfl⟩

end ClosureOperator
