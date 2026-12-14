/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.SymmetricKey.PRP
public import MathlibExt.Computability.Complexity

/-!
# Uniform block-cipher families

Families of permutations of $b(n)$-bit blocks indexed by $\kappa(n)$-bit keys, with uniform
polynomial-time lengths and evaluators, efficient randomized forward-query distinguishers, and the
block-cipher and PRP predicates on such families (`Cslib.Crypto.BlockCipher.uniformBlockCipher`).

## References

* [D. Boneh and V. Shoup,
  *A Graduate Course in Applied Cryptography* (Chapter 4)][boneh2023graduate]
-/

@[expose] public section

namespace Cslib.Crypto.BlockCipher

open MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.BitstringEncoding
open Cslib.Crypto.Framework

/-- A family of permutations of `b n`-bit blocks, indexed by `κ n`-bit keys. -/
abbrev CipherFamily (κ b : ℕ → ℕ) :=
  (n : ℕ) → (Fin (κ n) → Bool) → Equiv.Perm (Fin (b n) → Bool)

/-- Uniform polynomial-time lengths, with the security parameter and length output in unary.
This includes the usual polynomial bound on the number of key and block bits. -/
def UniformLength (length : ℕ → ℕ) : Prop :=
  ∃ compute : List Bool → List Bool, IsPolyTime compute ∧
    ∀ n, compute (List.replicate n true) = List.replicate (length n) true

/-- One deterministic polynomial-time evaluator for a whole keyed block-map family.
The input is the canonical encoding of `(1ⁿ, key bits, block bits)`. -/
def UniformEvaluator (κ b : ℕ → ℕ)
    (f : (n : ℕ) → (Fin (κ n) → Bool) → (Fin (b n) → Bool) → (Fin (b n) → Bool)) : Prop :=
  ∃ compute : List Bool → List Bool, IsPolyTime compute ∧
    ∀ n k x, compute (bitEncode (List.replicate n true, List.ofFn k, List.ofFn x)) =
      List.ofFn (f n k x)

/-- A uniform block cipher has efficient lengths, encryption and inverse encryption.
The permutation type supplies correctness: `(F n k).symm ((F n k) x) = x`. -/
def IsUniformBlockCipher (κ b : ℕ → ℕ) (F : CipherFamily κ b) : Prop :=
  UniformLength κ ∧ UniformLength b ∧
    UniformEvaluator κ b (fun n k x => F n k x) ∧
    UniformEvaluator κ b (fun n k x => (F n k).symm x)

/-- Efficient randomized adaptive forward-query distinguishers, represented extensionally.
One pair of polynomial-time transcript functions works at every parameter and for every oracle.
Coins and rounds have polynomial bounds in `n`; query and answer strings have at most `b n` bits.
Short queries are padded with false bits. Overlong queries halt as in `evalOracle`.

For polynomially bounded `b`, the input and every history have polynomial length in `n`, so
polynomial time for each transcript function gives polynomial total local computation. This bounds
only the transcript functions' work: the evaluator uses the cap `b n` outside them, so the whole
evaluator runs uniformly in polynomial time only when `b` is polynomial-time computable in unary, or
when the cap is supplied as an input. Equality of outputs against every oracle suffices for the
existing PRP experiments. This requirement bounds local computation as well as queries; it provides
no inverse oracle. -/
def PPTForward (b : ℕ → ℕ) (coins : Polynomial ℕ)
    (A : (n : ℕ) → (Fin (coins.eval n) → Bool) →
      OracleComp (Fin (b n) → Bool) (Fin (b n) → Bool) Bool) : Prop :=
  ∃ rounds : Polynomial ℕ,
    ∃ nextQ : List Bool × List (List Bool × List Bool) → List Bool,
    ∃ final : List Bool × List (List Bool × List Bool) → Bool,
      IsPolyTime nextQ ∧ IsPolyTime final ∧
        ∀ n r (O : (Fin (b n) → Bool) → (Fin (b n) → Bool)),
          (A n r).run O =
            Cslib.Complexity.Classes.evalOracle (b n) nextQ final
              (fun query => List.ofFn (O (fun i => query.getD i.val false)))
              (bitEncode (List.replicate n true, List.ofFn r)) (rounds.eval n) []

/-- **Uniform block-cipher families and their PRP refinement.** The missing data are the
block-cipher and PRP predicates on keyed permutation families, characterized by the two
equivalences below. A block cipher has polynomial-time computable key and block lengths and
one deterministic polynomial-time algorithm each for encryption and decryption. Keys range over
all `κ n`-bit strings, and each key acts as a permutation of all `b n`-bit strings. Decryption is
the inverse permutation, so `D(k, E(k, x)) = x` for every parameter, key and block.

A family is a PRP precisely when it is a uniform block cipher and, for every polynomial coin
bound, `PRPSecure` holds for `PPTForward` distinguishers. This uses the existing
`Cslib.Crypto.PRP.prpAdvantage`: the absolute difference of acceptance probabilities with a
uniform key and with a uniformly sampled permutation, with independent uniform coins. The
distinguishers are uniform, randomized, adaptive and have only forward-query access.

The security parameter is supplied as `1ⁿ`; the canonical product/list encodings have linear
overhead on bitstrings. Length outputs are unary, incorporating the standard polynomial bounds
on key and block lengths. The statement specifies predicates and does not assert the existence
of any secure block cipher.

Sources: D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, 2023,
Chapter 4; J. Katz and Y. Lindell, *Introduction to Modern Cryptography*, third edition,
CRC Press, 2020, the definitions of block ciphers and pseudorandom permutations. -/
def uniformBlockCipher (κ b : ℕ → ℕ) :
    { predicates : (CipherFamily κ b → Prop) × (CipherFamily κ b → Prop) //
      ∀ F : CipherFamily κ b,
        (predicates.1 F ↔ IsUniformBlockCipher κ b F) ∧
        (predicates.2 F ↔ predicates.1 F ∧
          ∀ coins : Polynomial ℕ,
            Cslib.Crypto.PRP.PRPSecure
              (S := fun n => Fin (coins.eval n) → Bool) F (PPTForward b coins)) } :=
  ⟨(fun F => IsUniformBlockCipher κ b F, fun F => IsUniformBlockCipher κ b F ∧
      ∀ coins : Polynomial ℕ,
        Cslib.Crypto.PRP.PRPSecure
          (S := fun n => Fin (coins.eval n) → Bool) F (PPTForward b coins)),
    fun _ => ⟨Iff.rfl, Iff.rfl⟩⟩

end Cslib.Crypto.BlockCipher
