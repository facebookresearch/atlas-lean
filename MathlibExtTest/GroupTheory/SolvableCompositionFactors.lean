/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.ZMod.Basic
import MathlibExt.GroupTheory.SolvableCompositionFactors

/-! # Regression tests for solvability through composition factors -/

set_option warningAsError true
set_option linter.style.longLine true

/-- In a finite solvable group every composition factor is cyclic of prime order. -/
example (G : Type*) [Group G] [Finite G] [Group.IsSolvable G] (m : ℕ) (s : Fin (m + 1) → Subgroup G)
    (hs : s 0 = ⊥ ∧ s (Fin.last m) = ⊤ ∧ ∀ i : Fin m, s i.castSucc ≤ s i.succ ∧
      ∃ _ : ((s i.castSucc).subgroupOf (s i.succ)).Normal,
        IsSimpleGroup (s i.succ ⧸ (s i.castSucc).subgroupOf (s i.succ)))
    (i : Fin m) :
    (Nat.card (s i.succ ⧸ (s i.castSucc).subgroupOf (s i.succ))).Prime := by
  have h13 := (Group.isSolvable_tfae_compositionFactors_cyclic_prime G).out 1 3
  obtain ⟨_, -, h⟩ := h13.mp inferInstance m s hs i
  exact h

/-- A trivial group has the composition series of length zero, so it is solvable. -/
example (G : Type*) [Group G] [Subsingleton G] : Group.IsSolvable G := by
  have h12 := (Group.isSolvable_tfae_compositionFactors_cyclic_prime G).out 1 2
  refine h12.mpr
    ⟨0, fun _ => ⊥, ⟨rfl, Subsingleton.elim _ _, fun i => i.elim0⟩, fun i => i.elim0⟩

/-- The cyclic group of order `6` is solvable, so its composition factors have prime order. -/
example (m : ℕ) (s : Fin (m + 1) → Subgroup (Multiplicative (ZMod 6)))
    (hs : s 0 = ⊥ ∧ s (Fin.last m) = ⊤ ∧ ∀ i : Fin m, s i.castSucc ≤ s i.succ ∧
      ∃ _ : ((s i.castSucc).subgroupOf (s i.succ)).Normal,
        IsSimpleGroup (s i.succ ⧸ (s i.castSucc).subgroupOf (s i.succ)))
    (i : Fin m) :
    ∃ _ : ((s i.castSucc).subgroupOf (s i.succ)).Normal,
      IsCyclic (s i.succ ⧸ (s i.castSucc).subgroupOf (s i.succ)) ∧
        (Nat.card (s i.succ ⧸ (s i.castSucc).subgroupOf (s i.succ))).Prime := by
  have h13 :=
    (Group.isSolvable_tfae_compositionFactors_cyclic_prime (Multiplicative (ZMod 6))).out 1 3
  exact h13.mp inferInstance m s hs i
