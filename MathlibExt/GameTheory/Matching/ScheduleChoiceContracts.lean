/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.Matching.ScheduleChoiceBoxes
public import MathlibExt.GameTheory.Matching.Contracts.Choice

/-! # Binary schedules and contract choice

The integer box with all bounds one is exactly the lattice of finite
menus on the finite item universe. The existing contracts API supplies
consistency and persistence for ranked quota choice.

Source: Alkan and Gale, <https://doi.org/10.1016/S0022-0531(03)00096-6>, §2, Example 1.
-/

@[expose] public section

namespace MathlibExt.GameTheory.Matching.ScheduleChoice

/-- An order isomorphism transports the choice axioms. In particular it
preserves the meet appearing in persistence, not just nesting of offers.

Derived here to relate the binary offer box to the finite-menu model.

Source: Alkan and Gale, <https://doi.org/10.1016/S0022-0531(03)00096-6>, §2–2.1. -/
def Choice.comap {α β : Type*} [Lattice α] [Lattice β] (C : Choice β) (e : α ≃o β) : Choice α where
  choose x := e.symm (C.choose (e x))
  contractive x := by
    apply e.le_iff_le.mp
    rw [e.apply_symm_apply]
    exact C.contractive _
  consistent hxy hy := by
    apply congrArg e.symm
    apply C.consistent _ (e.monotone hy)
    simpa only [e.apply_symm_apply] using e.monotone hxy
  persistent hx := by
    apply e.le_iff_le.mp
    rw [e.map_inf, e.apply_symm_apply, e.apply_symm_apply]
    exact C.persistent (e.monotone hx)

/-- A contract choice function satisfying irrelevance of rejected contracts
and substitutes is a consistent, persistent lattice choice function.

Derived here by identifying union, intersection, and inclusion with the
lattice operations on finite sets.

Source: Alkan and Gale, <https://doi.org/10.1016/S0022-0531(03)00096-6>, §2–2.1. -/
def ofContracts {X : Type*} [DecidableEq X] (F : Contracts.ChoiceFn X)
    (hc : F.IRC) (hp : F.Substitutes) : Choice (Finset X) where
  choose := F.choose
  contractive := F.choose_subset
  consistent := fun ha hb => hc _ _ ha hb
  persistent := fun h => hp _ _ h

/-- The zero-one integer box is order-isomorphic to finite menus. An item
belongs to the menu exactly when its schedule coordinate is one.

Derived here by constructing and checking the characteristic-vector inverse.

Source: Alkan and Gale, <https://doi.org/10.1016/S0022-0531(03)00096-6>, §2, discrete domain. -/
def binaryOffers (X : Type*) [Fintype X] [DecidableEq X] :
    (offerBox (fun _ : X => (1 : ℤ))) ≃o Finset X where
  toFun x := Finset.univ.filter (fun i => (x : X → ℤ) i = 1)
  invFun S := ⟨fun i => if i ∈ S then 1 else 0,
    fun i => by
      change (0 : ℤ) ≤ if i ∈ S then 1 else 0
      split_ifs <;> decide,
    fun i => by
      change (if i ∈ S then 1 else 0 : ℤ) ≤ 1
      split_ifs <;> decide⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    have hlo := x.property.1 i
    have hhi := x.property.2 i
    change 0 ≤ (x : X → ℤ) i at hlo
    change (x : X → ℤ) i ≤ 1 at hhi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with h
    · exact h.symm
    · omega
  right_inv S := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h : i ∈ S <;> simp [h]
  map_rel_iff' := by
    intro x y
    change (Finset.univ.filter (fun i => (x : X → ℤ) i = 1) ⊆
      Finset.univ.filter (fun i => (y : X → ℤ) i = 1)) ↔
        ∀ i, (x : X → ℤ) i ≤ (y : X → ℤ) i
    constructor
    · intro h i
      have hx := x.property.1 i
      have hy := x.property.2 i
      have hz := y.property.1 i
      change 0 ≤ (x : X → ℤ) i at hx
      change (x : X → ℤ) i ≤ 1 at hy
      change 0 ≤ (y : X → ℤ) i at hz
      change (x : X → ℤ) i ≤ (y : X → ℤ) i
      by_cases hi : (x : X → ℤ) i = 1
      · have hm := h (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
        exact (Finset.mem_filter.mp hm).2.symm ▸ hi.le
      · omega
    · intro h i hi
      have hx := (Finset.mem_filter.mp hi).2
      have hy := y.property.2 i
      change (y : X → ℤ) i ≤ 1 at hy
      have hxy := h i
      change (x : X → ℤ) i ≤ (y : X → ℤ) i at hxy
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega⟩

end MathlibExt.GameTheory.Matching.ScheduleChoice
