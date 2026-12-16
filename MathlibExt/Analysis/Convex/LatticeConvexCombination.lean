/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Algebra.Order.Module.Defs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic

/-!
# Infimum below a vanishing convex combination in an ordered vector lattice

If a convex combination `∑ i, r i • e i` of finitely many elements of an ordered real vector lattice
vanishes, then the infimum of the `e i` is nonpositive. Mathlib's `Finset.inf_le_centerMass` treats
linearly ordered targets; here the target is only a lattice (for instance a vector lattice of
functions), where the infimum need not be one of the `e i`.

## Main declarations

* `Finset.inf'_le_zero_of_sum_smul_eq_zero`
-/

@[expose] public section

namespace Finset

/-- In an ordered real vector lattice, if a convex combination of `e 0, …, e n` vanishes then the
infimum of the `e i` is nonpositive. -/
theorem inf'_le_zero_of_sum_smul_eq_zero {E : Type*} [Lattice E] [AddCommGroup E]
    [IsOrderedAddMonoid E] [Module ℝ E] [PosSMulMono ℝ E]
    {n : ℕ} (e : Fin (n + 1) → E) (r : Fin (n + 1) → ℝ)
    (hr_nonneg : ∀ i, 0 ≤ r i) (hr_sum : ∑ i, r i = 1)
    (hr_combo : ∑ i, r i • e i = 0) :
    Finset.univ.inf' Finset.univ_nonempty e ≤ 0 := by
  have h1 : ∀ j, Finset.univ.inf' Finset.univ_nonempty e ≤ e j :=
    fun j => Finset.inf'_le _ (Finset.mem_univ j)
  calc (Finset.univ.inf' Finset.univ_nonempty e : E)
      = (∑ j : Fin (n + 1), r j) • Finset.univ.inf' Finset.univ_nonempty e := by
          rw [hr_sum, one_smul]
    _ = ∑ j, r j • Finset.univ.inf' Finset.univ_nonempty e := by
          rw [Finset.sum_smul]
    _ ≤ ∑ j, r j • e j := by
          apply Finset.sum_le_sum
          intro j _
          exact smul_le_smul_of_nonneg_left (h1 j) (hr_nonneg j)
    _ = 0 := hr_combo

end Finset
