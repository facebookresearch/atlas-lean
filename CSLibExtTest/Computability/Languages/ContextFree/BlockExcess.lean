/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Languages.ContextFree.BlockExcess

/-! # Tests for excess-length languages -/

open Cslib.Language Cslib.Decidability

namespace CSLibExtTest.BlockExcess

private abbrev squares : Set ℕ := {n | ∃ k : ℕ, n = k * k}
private abbrev blocks (m n : ℕ) := List.replicate m false ++ List.replicate n true

-- A zero-sized first block recovers precisely the chosen length set.
example (S : Set ℕ) (n : ℕ) : List.replicate n true ∈ blockExcess S ↔ n ∈ S := by
  simpa using mem_blockExcess_iff S 0 n

example : [] ∈ blockExcess squares := ⟨0, 0, ⟨0, rfl⟩, rfl⟩

-- Since zero is a square, equality works. A deficit is not a zero excess.
example : blocks 2 2 ∈ blockExcess squares ∧ blocks 2 1 ∉ blockExcess squares := by
  simp only [blocks, mem_blockExcess_iff]
  refine ⟨⟨0, ⟨0, rfl⟩, rfl⟩, ?_⟩
  rintro ⟨k, -, h⟩
  omega

example : blocks 3 7 ∈ blockExcess squares :=
  (mem_blockExcess_iff _ _ _).mpr ⟨4, ⟨2, rfl⟩, rfl⟩

example : blocks 3 5 ∉ blockExcess squares := by
  intro h
  obtain ⟨_, ⟨k, rfl⟩, he⟩ := (mem_blockExcess_iff _ _ _).mp h
  by_cases hk : k ≤ 1
  · have hsq := Nat.mul_le_mul hk hk
    omega
  · have hsq := Nat.mul_le_mul (show 2 ≤ k by omega) (show 2 ≤ k by omega)
    omega

-- The strictly stronger classification gives the source's nonregularity as well.
example : ¬ (blockExcess squares).IsRegular := fun h =>
  squareBlockExcess_not_isContextFree (IsRegular.isContextFree h)

-- An infinite allowed set with a nontrivial period gives a positive instance.
example : (blockExcess {n | n % 2 = 1}).IsContextFree := by
  apply (blockExcess_isContextFree_iff _).mpr
  apply (unaryLang_isContextFree_iff_periodic _).mpr
  exact ⟨0, 2, by decide, fun n _ => by change n % 2 = 1 ↔ (n + 2) % 2 = 1; omega⟩

end CSLibExtTest.BlockExcess
