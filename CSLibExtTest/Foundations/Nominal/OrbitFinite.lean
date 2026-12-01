/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Foundations.Nominal.OrbitFinite
import Mathlib.Algebra.Group.Action.End
import Mathlib.Algebra.Order.Group.Action.End
import Mathlib.Algebra.Order.Ring.Rat

namespace Cslib.Nominal.Tests

open scoped Pointwise

private abbrev Symmetry := Equiv.Perm ℕ
private abbrev Stabilizer (s : Finset ℕ) := fixingSubgroup Symmetry (s : Set ℕ)

private def emptyStabilizer (g : Symmetry) : Stabilizer ∅ :=
  ⟨g, (mem_fixingSubgroup_iff Symmetry).mpr fun _ h => False.elim (Finset.notMem_empty _ h)⟩

-- Pointwise support by two atoms is stronger than preserving the pair as a set.
example : MulAction.Supports Symmetry (({0, 1} : Finset ℕ) : Set ℕ) (0 : ℕ) :=
  MulAction.supports_of_mem Symmetry (by simp)

example : ¬MulAction.Supports Symmetry (∅ : Set ℕ) (0 : ℕ) := by
  intro hs
  have h := hs (Equiv.swap 0 1) (fun {_} ha => False.elim ha)
  change Equiv.swap (0 : ℕ) 1 0 = 0 at h
  rw [Equiv.swap_apply_left] at h
  exact (by decide : (1 : ℕ) ≠ 0) h

-- A relation's support acts on the two inputs simultaneously.
example : SupportsRelation (G := Symmetry) (∅ : Finset ℕ) (fun x y : ℕ => x = y) := by
  apply supportsRelation_iff.mpr
  intro g x y
  exact g.val.injective.eq_iff

-- An infinite equality-atom set has one orbit with the empty support.
example : OrbitFinite (G := Symmetry) (A := ℕ) (Set.univ : Set ℕ) := by
  refine ⟨∅, set_support_iff.mpr (fun _ _ => Iff.rfl),
    {0}, Set.finite_singleton 0, Set.subset_univ _, ?_⟩
  intro x _
  exact ⟨0, Set.mem_singleton 0,
    MulAction.mem_orbit_iff.mpr ⟨emptyStabilizer (Equiv.swap 0 x), Equiv.swap_apply_left _ _⟩⟩

-- The even-number set has no finite support: swap opposite parities outside the support.
example : ¬OrbitFinite (G := Symmetry) (A := ℕ) {x : ℕ | x % 2 = 0} := by
  intro h
  obtain ⟨s, hs, _, _, _, _⟩ := h
  let e := 2 * (s.sup id + 1)
  let o := e + 1
  let σ : Symmetry := Equiv.swap e o
  have hfix : σ ∈ Stabilizer s := by
    apply (mem_fixingSubgroup_iff Symmetry).mpr
    intro a ha
    have hle : a ≤ s.sup id := Finset.le_sup (f := id) ha
    change Equiv.swap e o a = a
    exact Equiv.swap_apply_of_ne_of_ne (by dsimp [e]; omega) (by dsimp [o, e]; omega)
  have hm := (set_support_iff.mp hs ⟨σ, hfix⟩ e).mpr (by dsimp [e]; omega)
  change Equiv.swap e o e % 2 = 0 at hm
  rw [Equiv.swap_apply_left] at hm
  dsimp [o, e] at hm
  omega

-- Ordered rational atoms: the two endpoints support their open interval (Example 3.6).
example (a b : ℚ) : MulAction.Supports (ℚ ≃o ℚ) (({a, b} : Finset ℚ) : Set ℚ) (Set.Ioo a b) := by
  apply set_support_iff.mpr
  intro g x
  have ha := (mem_fixingSubgroup_iff (ℚ ≃o ℚ)).mp g.property a (by simp)
  have hb := (mem_fixingSubgroup_iff (ℚ ≃o ℚ)).mp g.property b (by simp)
  change g.val a = a at ha
  change g.val b = b at hb
  change (a < g.val x ∧ g.val x < b) ↔ a < x ∧ x < b
  have h : (g.val a < g.val x ∧ g.val x < g.val b) ↔ a < x ∧ x < b :=
    g.val.lt_iff_lt.and g.val.lt_iff_lt
  simpa only [ha, hb] using h

end Cslib.Nominal.Tests
