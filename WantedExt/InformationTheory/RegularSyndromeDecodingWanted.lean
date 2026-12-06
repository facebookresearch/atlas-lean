/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Coding.LinearCode
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

namespace Cslib.CodingTheory.RegularSyndromeDecodingWanted

open Matrix

/-- Each chunk of a regular binary word contains exactly one nonzero coordinate. -/
def IsRegularWord {w m : ℕ} (x : Fin w × Fin m → ZMod 2) : Prop :=
  ∀ j : Fin w, ∃! i : Fin m, x (j, i) ≠ 0

/-- Put a `1` at the chosen position in each chunk and zeros elsewhere. -/
def regularWordOfPositions {w m : ℕ} (p : Fin w → Fin m) : Fin w × Fin m → ZMod 2 :=
  fun c ↦ if c.2 = p c.1 then 1 else 0

/-- The solution set of regular syndrome decoding for the matrix `H` and syndrome `y`. -/
def regularSyndromeSolutions {w m r : ℕ}
    (H : Matrix (Fin r) (Fin w × Fin m) (ZMod 2)) (y : Fin r → ZMod 2) :
    Set (Fin w × Fin m → ZMod 2) :=
  {x | IsRegularWord x ∧ LinearCode.syndrome H x = y}

/-- **Regular words and regular syndrome decoding.** Binary words have `w` chunks of `m`
positions, hence length `w * m`. Regularity is equivalent to every chunk having Hamming weight
one. Every regular word has weight `w`, and placing a `1` at one chosen position per chunk
bijects position choices with regular words. For a parity-check matrix `H` and syndrome `y`,
the search problem asks for an element of the regular solution set satisfying `H *ᵥ x = y`.
At syndrome zero this is the set of regular words in `LinearCode.ofParityCheck H`.

Chunk parameters are natural numbers: with no chunks regularity is vacuous, and a positive
number of empty chunks admits no regular word. The solution set need not be nonempty.
Cryptographic hardness is contextual motivation, not a conclusion of this statement.

Sources: D. Augot, M. Finiasz, and N. Sendrier, *A Family of Fast Syndrome Based Cryptographic
Hash Functions*, Mycrypt 2005, Definition 1 (§2.2) and §3.1; T. Feneuil, A. Joux, and M. Rivain,
*Syndrome Decoding in the Head: Shorter Signatures from Zero-Knowledge Proofs*, CRYPTO 2022;
E. Carozza, G. Couteau, and A. Joux, *Short Signatures from Regular Syndrome Decoding in the
Head*, EUROCRYPT 2023, Definition 2 and the regular example in §2.1. -/
theorem_wanted regularSyndromeDecoding (w m r : ℕ)
    (H : Matrix (Fin r) (Fin w × Fin m) (ZMod 2)) (y : Fin r → ZMod 2) :
    Fintype.card (Fin w × Fin m) = w * m ∧
    (∀ x : Fin w × Fin m → ZMod 2,
      IsRegularWord x ↔ ∀ j : Fin w, hammingNorm (fun i : Fin m ↦ x (j, i)) = 1) ∧
    (∀ x : Fin w × Fin m → ZMod 2, IsRegularWord x → hammingNorm x = w) ∧
    Set.BijOn (regularWordOfPositions (w := w) (m := m)) Set.univ
      {x | IsRegularWord x} ∧
    (∀ x : Fin w × Fin m → ZMod 2,
      x ∈ regularSyndromeSolutions H y ↔ IsRegularWord x ∧ H *ᵥ x = y) ∧
    regularSyndromeSolutions H 0 =
      {x | IsRegularWord x ∧ x ∈ LinearCode.ofParityCheck H}

end Cslib.CodingTheory.RegularSyndromeDecodingWanted
