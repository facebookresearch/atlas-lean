/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Matching.GaleShapleyRankings
public import Mathlib.Data.Finite.Perm

/-!
# The number of strict rankings

A finite set of `m` alternatives has exactly `m!` strict rankings (`card_strictTotalOrder`). The
count transports the correspondence `rankingEquiv` between permutations of `{0, …, m - 1}` and
strict total orders on it along a numbering of the alternatives (`strictTotalOrderCongr`). With at
most one alternative there is exactly one ranking (`card_strictTotalOrder_of_card_le_one`).
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.Matching.GaleShapley

open MathlibExt.Order

/-- **Relabeling strict total orders.** A bijection `e : α ≃ β` carries strict total orders on `α`
to strict total orders on `β`: `x` is below `y` after relabeling exactly when `e.symm x` is below
`e.symm y` before. -/
def strictTotalOrderCongr {α β : Type*} (e : α ≃ β) : StrictTotalOrder α ≃ StrictTotalOrder β where
  toFun r :=
    { lt := fun x y => r.lt (e.symm x) (e.symm y)
      irrefl := fun x => r.irrefl (e.symm x)
      trans := fun h₁ h₂ => r.trans h₁ h₂
      total := fun h => r.total fun h' => h (e.symm.injective h') }
  invFun s :=
    { lt := fun x y => s.lt (e x) (e y)
      irrefl := fun x => s.irrefl (e x)
      trans := fun h₁ h₂ => s.trans h₁ h₂
      total := fun h => s.total fun h' => h (e.injective h') }
  left_inv r := by
    ext x y
    simp only [Equiv.symm_apply_apply]
  right_inv s := by
    ext x y
    simp only [Equiv.apply_symm_apply]

/-- **There are `m!` strict rankings.** A finite type with `m` elements carries exactly `m!`
strict total orders. -/
theorem card_strictTotalOrder (α : Type*) [Fintype α] :
    Nat.card (StrictTotalOrder α) = (Fintype.card α).factorial := by
  rw [Nat.card_congr ((strictTotalOrderCongr (Fintype.equivFin α)).trans
      (rankingEquiv (Fintype.card α)).symm), Nat.card_perm, Nat.card_eq_fintype_card,
    Fintype.card_fin]

/-- With at most one element there is exactly one strict total order. -/
theorem card_strictTotalOrder_of_card_le_one {α : Type*} [Fintype α]
    (h : Fintype.card α ≤ 1) : Nat.card (StrictTotalOrder α) = 1 := by
  rw [card_strictTotalOrder]
  obtain h0 | h1 : Fintype.card α = 0 ∨ Fintype.card α = 1 := by omega
  · rw [h0, Nat.factorial_zero]
  · rw [h1, Nat.factorial_one]

end Cslib.Algorithms.Lean.Matching.GaleShapley
