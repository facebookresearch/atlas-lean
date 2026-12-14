/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.LocallyDecodableCode

/-! # Locally decodable codes: the defining conditions and the Hadamard instance -/

namespace Cslib.CodingTheory.LocallyDecodableCodeTests

open Cslib.CodingTheory

-- The Hadamard code of dimension `k`, with its `2 ^ k` positions in the fixed order.
private noncomputable def hadamardCode (k : ℕ) : (Fin k → ZMod 2) → (Fin (2 ^ k) → ZMod 2) :=
  fun x j => (Equiv.refl (ZMod 2)).symm
    (Hadamard.encode x (hadamardPositionsEquiv k (Fin.cast rfl j)))

-- The Hadamard code of dimension three is a `(2, 1/8, 1/4)`-LDC: the success probability
-- `1/2 + 1/4 = 1 - 2 * (1/8)` within relative distance `1/8`.
example : (locallyDecodableCode (Γ := ZMod 2) 3 (2 ^ 3) 2 (by positivity) (1 / 8) 0 (1 / 4)
    ⟨by norm_num, by norm_num⟩ le_rfl (by norm_num) (hadamardCode 3)).1.locallyDecodable :=
  (locallyDecodableCode (Γ := ZMod 2) 3 (2 ^ 3) 2 (by positivity) (1 / 8) 0 (1 / 4)
    ⟨by norm_num, by norm_num⟩ le_rfl (by norm_num) (hadamardCode 3)).2.2.2.2
    (Equiv.refl (ZMod 2)) rfl rfl (by norm_num) rfl

-- Past relative distance `1/4` the advantage `1/2 - 2δ` is negative and the instance still holds:
-- at `δ = 1` the guaranteed success probability `1/2 + (1/2 - 2)` is below zero.
example : (locallyDecodableCode (Γ := ZMod 2) 2 (2 ^ 2) 2 (by positivity) 1 0 (1 / 2 - 2 * 1)
    ⟨by norm_num, le_rfl⟩ le_rfl (by norm_num) (hadamardCode 2)).1.locallyDecodable :=
  (locallyDecodableCode (Γ := ZMod 2) 2 (2 ^ 2) 2 (by positivity) 1 0 (1 / 2 - 2 * 1)
    ⟨by norm_num, le_rfl⟩ le_rfl (by norm_num) (hadamardCode 2)).2.2.2.2
    (Equiv.refl (ZMod 2)) rfl rfl rfl rfl

-- A decoder that outputs the bit `0` without reading anything makes no queries and reads
-- no position: it is query bounded for every `q` and meets the read bound of a smooth decoder
-- for every `c ≥ 0`.
private noncomputable def silentDecoder (k n : ℕ) : OracleDecoder (ZMod 2) k n :=
  fun _ => PMF.pure (.output 0)

example (k n q : ℕ) : QueryBounded (silentDecoder k n) q := by
  intro i t ht w
  rw [silentDecoder, PMF.support_pure, Set.mem_singleton_iff] at ht
  subst ht
  simp [OracleQueryTree.run]

example (k n : ℕ) (i : Fin k) (w : Fin n → ZMod 2) (j : Fin n) :
    expectedReads (silentDecoder k n) i w j = 0 := by
  simp [expectedReads, silentDecoder, PMF.pure_apply, OracleQueryTree.run]

-- The silent decoder outputs the bit `0` with probability `1` on every oracle word.
example (k n : ℕ) (i : Fin k) (w : Fin n → ZMod 2) :
    decodingProbability (silentDecoder k n) i w 0 = 1 := by
  simp [decodingProbability, silentDecoder, OracleQueryTree.run]

-- The docstring's own instance: the Hadamard code with `C x j = Hadamard.encode x
-- (hadamardPositionsEquiv k j)` is a `(2, δ, 1/2 - 2δ)`-LDC for every `δ ∈ [0, 1]`.
example (k : ℕ) (δ : ℝ) (hδ : δ ∈ Set.Icc 0 1) :
    (locallyDecodableCode (Γ := ZMod 2) k (2 ^ k) 2 (by positivity) δ 0 (1 / 2 - 2 * δ) hδ
      le_rfl (by linarith [hδ.1])
      (fun x j => Hadamard.encode x (hadamardPositionsEquiv k j))).1.locallyDecodable :=
  (locallyDecodableCode (Γ := ZMod 2) k (2 ^ k) 2 (by positivity) δ 0 (1 / 2 - 2 * δ) hδ
      le_rfl (by linarith [hδ.1]) _).2.2.2.2 (Equiv.refl _) rfl rfl rfl rfl

-- Repeated reads are counted: a tree that reads position `j` twice reads it twice in
-- expectation.
example (k n : ℕ) (i : Fin k) (w : Fin n → ZMod 2) (j : Fin n) :
    expectedReads
      (fun _ => PMF.pure (OracleQueryTree.query j fun _ => .query j fun b => .output b))
      i w j = 2 := by
  simp [expectedReads, PMF.pure_apply, OracleQueryTree.run]

end Cslib.CodingTheory.LocallyDecodableCodeTests
