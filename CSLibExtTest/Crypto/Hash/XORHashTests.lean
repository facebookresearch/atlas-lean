/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.Hash.XORHash
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel

/-! # Regression checks for the XOR-hash

* The empty message hashes to `0`, a one-block message `[a]` to `F k (0, a)` (position `1`), and
  a two-block message `[a, b]` to `F k (0, a) + F k (1, b)`.
* Over `{0,1}^w`, written `Fin w → ZMod 2` with bitwise XOR as its addition:
  - the hashes of `A‖C`, `A'‖C` and `A‖C'` add up to the hash of `A'‖C'` (Bellare, Guérin and
    Rogaway's attack on the tag without its seed term, §2, p. 6);
  - replacing the second block `b` by `b'` adds `F k (1, b) + F k (1, b')` to the hash (their
    incrementality, §2, p. 5).
* Positions matter: for a keyed function that reads the position, swapping the two blocks of a
  message changes its hash.
-/

namespace Cslib.Crypto.UniversalHashing

variable {K B Y : Type*} [AddCommMonoid Y]

/-- The empty message hashes to `0`. -/
example {L : ℕ} (F : K → Fin L × B → Y) (k : K) : xorHash F k ⟨[], Nat.zero_le L⟩ = 0 := by
  simp [xorHash]

/-- A one-block message hashes to the value at its block tagged with position `1`. -/
example {L : ℕ} (F : K → Fin (L + 1) × B → Y) (k : K) (a : B) :
    xorHash F k ⟨[a], by simp⟩ = F k (0, a) := by
  simp [xorHash]

/-- A two-block message hashes to the sum of the values at its two tagged blocks. -/
example {L : ℕ} (F : K → Fin (L + 2) × B → Y) (k : K) (a b : B) :
    xorHash F k ⟨[a, b], by simp⟩ = F k (0, a) + F k (1, b) := by
  have h1 : (Fin.castLE (by omega) (1 : Fin 2) : Fin (L + 2)) = 1 := Fin.ext (by simp)
  simp [xorHash, Fin.sum_univ_two, h1]

-- Bitwise XOR of a bit string with itself is the zero string.
private theorem add_self_bits {w : ℕ} (x : Fin w → ZMod 2) : x + x = 0 :=
  funext fun i => CharTwo.add_self_eq_zero (x i)

/-- Over `{0,1}^w`, the hashes of `A‖C`, `A'‖C` and `A‖C'` add up to the hash of `A'‖C'`. -/
example {w : ℕ} (F : K → Fin 2 × B → (Fin w → ZMod 2)) (k : K) (A A' C C' : B) :
    xorHash F k ⟨[A, C], le_rfl⟩ + xorHash F k ⟨[A', C], le_rfl⟩ + xorHash F k ⟨[A, C'], le_rfl⟩ =
      xorHash F k ⟨[A', C'], le_rfl⟩ := by
  have h (x y z v : Fin w → ZMod 2) : x + y + (z + y) + (x + v) = x + x + (y + y) + (z + v) := by
    abel
  simp [xorHash, Fin.sum_univ_two]
  rw [h, add_self_bits, add_self_bits, zero_add, zero_add]

/-- Over `{0,1}^w`, replacing the second block `b` by `b'` adds `F k (1, b) + F k (1, b')`. -/
example {w : ℕ} (F : K → Fin 2 × B → (Fin w → ZMod 2)) (k : K) (a b b' : B) :
    xorHash F k ⟨[a, b'], le_rfl⟩ = xorHash F k ⟨[a, b], le_rfl⟩ + F k (1, b) + F k (1, b') := by
  simp [xorHash, Fin.sum_univ_two]
  rw [add_assoc, add_self_bits, add_zero]

/-- A keyed function on two positions that reads the position: `1` at a `true` block in the
first position, `0` elsewhere. -/
private def firstTrue : Unit → Fin 2 × Bool → ZMod 2 := fun _ x => if x.1 = 0 ∧ x.2 then 1 else 0

/-- Swapping the two blocks of `true‖false` changes its hash from `1` to `0`. -/
example : xorHash firstTrue () ⟨[true, false], le_rfl⟩ = 1 ∧
    xorHash firstTrue () ⟨[false, true], le_rfl⟩ = 0 := by
  constructor <;> decide

end Cslib.Crypto.UniversalHashing
