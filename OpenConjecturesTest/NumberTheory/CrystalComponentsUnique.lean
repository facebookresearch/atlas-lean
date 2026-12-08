/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import OpenConjectures.NumberTheory.CrystalComponentsUnique.Statement
public import Mathlib.Tactic.NormNum

@[expose] public section

open OpenConjectures.NumberTheory.CrystalComponentsUnique

example : IsCrystalWithComponents 35 5 7 := by
  norm_num [IsCrystalWithComponents, Nat.odd_iff]
example : IsCrystalWithComponents 35 7 5 := by
  norm_num [IsCrystalWithComponents, Nat.odd_iff]
example : ¬ IsCrystalWithComponents 9 3 3 := by
  norm_num [IsCrystalWithComponents, Nat.odd_iff]
example : ¬ IsCrystalWithComponents 1 1 1 := by
  norm_num [IsCrystalWithComponents, Nat.odd_iff]
example : ¬ IsCrystalWithComponents 6 2 3 := by
  norm_num [IsCrystalWithComponents, Nat.odd_iff]
example (h : crystal_components_unique) (c d : ℕ)
    (hcd : IsCrystalWithComponents 35 c d) : c = 5 ∨ c = 7 := by
  have all_crystals : ∀ n a b c d : ℕ, IsCrystalWithComponents n a b →
      IsCrystalWithComponents n c d → ({a, b} : Finset ℕ) = {c, d} := h
  have heq := all_crystals 35 5 7 c d
    (by norm_num [IsCrystalWithComponents, Nat.odd_iff]) hcd
  have hc : c ∈ ({5, 7} : Finset ℕ) := heq.symm ▸ (by simp : c ∈ ({c, d} : Finset ℕ))
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hc

-- Odd nontrivial factors with half-integral B: the factor2 in the denominator is essential.
example : ¬ IsCrystalWithComponents 195 13 15 := by
  norm_num [IsCrystalWithComponents, Nat.odd_iff]
