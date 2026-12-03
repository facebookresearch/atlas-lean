/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Coding.LinearCode
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Batteries.Util.ProofWanted

/-!
# Distance of a uniform random binary generator matrix

Every binary `k × n` matrix has the same probability, so the probability of an event is its
cardinality divided by `2^(k*n)`. This distribution is on all matrices, not just full-rank
matrices or their distinct row spaces. The code is the range of the existing linear encoder.
-/

public section

namespace Cslib.CodingTheory

/-- **Distance of random binary linear codes.** Let `k`, `n`, `d` and `t` be natural numbers,
with `2d ≤ n` and `k+t ≤ n(1−H₂(d/n))`, where `H₂` is binary entropy in bits. Choose a binary
`k × n` matrix uniformly. With probability strictly greater than `1−2⁻ᵗ`, the generator has
row rank `k`, every two distinct messages encode at Hamming distance at least `d`, and the
row code has minimum distance at least `d`. Full row rank is part of the event even at `d = 0`:
separation at distance zero alone does not rule out collisions.

Source: V. Guruswami, A. Rudra and M. Sudan, *Essential Coding Theory*, §4.2.2 (the random
generator proof of Theorem 4.2.1); O. Goldreich, *Computational Complexity: A Conceptual
Perspective*, 2008. -/
theorem_wanted random_binary_generator_distance (k n d t : ℕ) (hd : 2 * d ≤ n)
    (hr : (k : ℝ) + t ≤ n * (1 - Real.binEntropy ((d : ℝ) / n) / Real.log 2)) :
    let good : Set (Matrix (Fin k) (Fin n) (ZMod 2)) := {G |
      G.rank = k ∧
        (∀ x y : Fin k → ZMod 2, x ≠ y →
          d ≤ hammingDist (LinearCode.encode G x) (LinearCode.encode G y)) ∧
        (d : ℕ∞) ≤ (LinearCode.ofGenerator G).minDist}
    1 - 1 / (2 : ℝ) ^ t < (Nat.card good : ℝ) / (2 : ℝ) ^ (k * n)

-- At target distance zero, separation is vacuous for the zero generator, but full rank fails.
example : let G : Matrix (Fin 1) (Fin 1) (ZMod 2) := 0
    (∀ x y : Fin 1 → ZMod 2, x ≠ y →
      0 ≤ hammingDist (LinearCode.encode G x) (LinearCode.encode G y)) ∧ G.rank ≠ 1 := by
  dsimp only
  exact ⟨fun _ _ _ ↦ Nat.zero_le _, by simp⟩

-- Exactly one of the two one-entry generators satisfies the joint event at distance zero.
example : let good : Set (Matrix (Fin 1) (Fin 1) (ZMod 2)) := {G |
    G.rank = 1 ∧ (∀ x y : Fin 1 → ZMod 2, x ≠ y →
      0 ≤ hammingDist (LinearCode.encode G x) (LinearCode.encode G y)) ∧
      (0 : ℕ∞) ≤ (LinearCode.ofGenerator G).minDist}
    (Nat.card good : ℝ) / 2 = 1 / 2 := by
  dsimp only
  have hs : {G : Matrix (Fin 1) (Fin 1) (ZMod 2) | G.rank = 1 ∧
      (∀ x y : Fin 1 → ZMod 2, x ≠ y →
        0 ≤ hammingDist (LinearCode.encode G x) (LinearCode.encode G y)) ∧
      (0 : ℕ∞) ≤ (LinearCode.ofGenerator G).minDist} = {1} := by
    ext G
    have h01 : ∀ A : Matrix (Fin 1) (Fin 1) (ZMod 2), A = 0 ∨ A = 1 := by decide
    rcases h01 G with rfl | rfl <;> simp
  rw [hs]
  simp

end Cslib.CodingTheory
