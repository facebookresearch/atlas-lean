/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.ComputerScience.IndexPairs
import Mathlib.Tactic.NormNum

/-!
# Tests for the index-pair injection

Checks of `PNat.exists_injective_pairing_le_mul_sq` that combine its clauses so that no
trivial witness proves them: one injection with a quadratic bound along the infinite
family `j ↦ (1, j)` that is also injective and separates two of its values, and one
serializer matching a family depending on both `i` and `j` at two distinct pairs at once.
-/

@[expose] public section

namespace MathlibExtTest.ComputerScience.IndexPairs

example : ∃ (φ : ℕ+ × ℕ+ → ℕ+) (C : ℕ),
    0 < C ∧ Function.Injective φ ∧
      (∀ j : ℕ+, (φ (1, j) : ℕ) ≤ C * (j : ℕ) ^ 2) ∧
      φ (1, ⟨2, by norm_num⟩) ≠ φ (1, ⟨3, by norm_num⟩) := by
  -- Pin the `Type` universes since serialization is unused below.
  obtain ⟨φ, C, hC, hinj, hbound, _⟩ := PNat.exists_injective_pairing_le_mul_sq.{0, 0}
  refine ⟨φ, C, hC, hinj, fun j => by simpa [PNat.one_coe] using hbound 1 j, ?_⟩
  intro hcon
  have hpair := hinj hcon
  have h23 : (⟨2, by norm_num⟩ : ℕ+) = ⟨3, by norm_num⟩ := congrArg Prod.snd hpair
  have h23n : (2 : ℕ) = 3 := congrArg (fun q : ℕ+ => (q : ℕ)) h23
  norm_num at h23n

example : ∃ (φ : ℕ+ × ℕ+ → ℕ+) (s : ℕ+ → ℕ → ℕ),
    Function.Injective φ ∧
      s (φ (⟨2, by norm_num⟩, ⟨3, by norm_num⟩)) 7 = 2 * 3 + 7 ∧
      s (φ (⟨5, by norm_num⟩, ⟨7, by norm_num⟩)) 7 = 5 * 7 + 7 := by
  obtain ⟨φ, _, _, hinj, _, hser⟩ := PNat.exists_injective_pairing_le_mul_sq
  obtain ⟨s, hs⟩ := hser ℕ ℕ (fun i j x => (i : ℕ) * (j : ℕ) + x)
  exact ⟨φ, s, hinj, hs ⟨2, by norm_num⟩ ⟨3, by norm_num⟩ 7,
    hs ⟨5, by norm_num⟩ ⟨7, by norm_num⟩ 7⟩

end MathlibExtTest.ComputerScience.IndexPairs
