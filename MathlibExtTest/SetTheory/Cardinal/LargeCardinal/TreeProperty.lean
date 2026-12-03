/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.SetTheory.Cardinal.LargeCardinal.TreeProperty

/-! # Tests for the tree property -/

open Cardinal MetaMathlibExt

namespace MathlibExtTest.SetTheory.TreeProperty

private theorem nat_level (n : ℕ) : level ℕ (n : Ordinal) = {n} := by
  ext x
  change WellFounded.rank (fun a b : ℕ => a < b) x = (n : Ordinal) ↔ x ∈ ({n} : Set ℕ)
  simp [WellFounded.rank_eq_typein, Ordinal.typein_lt_nat]

private theorem nat_isTreeAt : IsTreeAt ℵ₀ ℕ := by
  refine ⟨?_, ?_, ?_⟩
  · intro x a ha b hb hab
    exact le_total a b
  · intro n
    refine ⟨(n : Ordinal), ?_, ?_⟩
    · simpa only [Cardinal.ord_aleph0] using Ordinal.natCast_lt_omega0 n
    · simp [nat_level]
  · intro a ha
    have ha' : a < Ordinal.omega0 := by simpa only [Cardinal.ord_aleph0] using ha
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp ha'
    rw [nat_level, Cardinal.mk_singleton]
    exact ⟨⟨n, by simp⟩, Cardinal.one_lt_aleph0⟩

/-- The natural-number chain has a node at each finite level and no uncountable chain. -/
example (C : Set ℕ) (hC : IsChain (· ≤ ·) C) : #C ≤ ℵ₀ :=
  nat_isTreeAt.chain_mk_le hC

/-- The natural-number tree is not Aronszajn: the whole tree is a chain of size `ℵ₀`. -/
example : ¬ IsAronszajnTreeAt ℵ₀ ℕ :=
  nat_isTreeAt.not_isAronszajnTreeAt_iff.mpr
    ⟨Set.univ, fun a _ b _ _ => le_total a b, by simp⟩

example : ¬ HasTreeProperty (1 : Cardinal) :=
  fun h => (not_le_of_gt Cardinal.one_lt_aleph0) h.1

end MathlibExtTest.SetTheory.TreeProperty
