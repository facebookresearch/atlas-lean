/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.FieldTheory.Finite.GaloisGroupGeneratedByFrobenius

/-!
# Tests for the Galois group of a finite extension of `𝔽_q`

The Galois group is cyclic, and every automorphism is a power of the `q`-th power map.
-/

namespace MathlibExtTest.FieldTheory.Finite.GaloisGroupGeneratedByFrobenius

open MetaMathlibExt

example (K L : Type*) [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L] (n : ℕ)
    (hn : 1 ≤ n) (hL : Fintype.card L = Fintype.card K ^ n) : IsCyclic (L ≃ₐ[K] L) := by
  obtain ⟨-, φ, -, hφ⟩ := isGalois_and_zpowers_frobenius_eq_top K L n hn hL
  exact ⟨φ, fun σ => Subgroup.mem_zpowers_iff.mp (hφ ▸ Subgroup.mem_top σ)⟩

example (K L : Type*) [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L] (n : ℕ)
    (hn : 1 ≤ n) (hL : Fintype.card L = Fintype.card K ^ n) (σ : L ≃ₐ[K] L) :
    ∃ φ : L ≃ₐ[K] L, (∀ t, φ t = t ^ Fintype.card K) ∧ ∃ k : ℤ, φ ^ k = σ := by
  obtain ⟨-, φ, hφ, htop⟩ := isGalois_and_zpowers_frobenius_eq_top K L n hn hL
  exact ⟨φ, hφ, Subgroup.mem_zpowers_iff.mp (htop ▸ Subgroup.mem_top σ)⟩

end MathlibExtTest.FieldTheory.Finite.GaloisGroupGeneratedByFrobenius
