/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.SymmetricKey.MessageRecovery

@[expose] public section

namespace Cslib.Crypto.SymmetricKey.MessageRecovery

open Cslib.Crypto.Framework Cslib.Crypto.PublicKey.SemanticSecurity

universe u v w

/-- **Semantic security implies security against message recovery.** For uniform `L`-bit
messages, the recovery probability is at most `2^{-L}` plus the distinguishing advantage of
`A.toSSAdversary`. This adversary samples two independent uniform messages, runs `A` once,
and compares its answer with the second message. Its explicit construction records this
overhead; the framework does not define machine running time or efficient adversaries.
The bound therefore holds for every recovery adversary, including efficient ones.

The prerequisite `SemanticallySecure` is applied to `oneTimePKE S`, which samples a fresh
private key for its single encryption. With error `ε`, recovery probability is at most
`2^{-L} + ε`. This prerequisite quantifies over all functions and expresses statistical
security. The distinguishing advantage below is twice the framework's guessing advantage.

Equal message lengths are necessary: on `{0, 00}`, equal-length pairs are identical, the
identity cipher is semantically secure with error zero, and echoing the ciphertext recovers
the message with probability `1/2` more than uniform guessing. This counterexample is the
page's refinement, rather than an example from the textbook.

Source: D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6
(2023), §2.2.2, Attack Game 2.1, and §2.2.3.1, Attack Game 2.2 and Theorem 2.7. -/
theorem_wanted semanticSecurity_implies_messageRecovery :
    (∀ (L : ℕ) {K : Type u} {C : Type v} {R : Type w}
        (S : SymmEncScheme (BitVec L) K C) (A : MRAdversary (BitVec L) C R),
      A.toSSAdversary.QueryBounded 0 ∧
        winProb (mrExp S A) ≤ ((2 : ℝ) ^ L)⁻¹ +
          advantage (cpaExp S A.toSSAdversary false) (cpaExp S A.toSSAdversary true)) ∧
    (∀ (L : ℕ) {K : Type u} {C : Type v} {R : Type w}
        (S : SymmEncScheme (BitVec L) K C) (A : MRAdversary (BitVec L) C R) (ε : ℝ),
      SemanticallySecure (oneTimePKE S) (fun _ => L) A.coins Unit (BitVec L) ε →
        winProb (mrExp S A) ≤ ((2 : ℝ) ^ L)⁻¹ + ε) ∧
    (∀ m₀ m₁ : zeroOrDoubleZero,
      (m₀ : List Bool).length = (m₁ : List Bool).length → m₀ = m₁) ∧
    (∀ {R : Type w} (B : CPAAdversary zeroOrDoubleZero zeroOrDoubleZero R),
      B.QueryBounded 0 →
      (∀ r ∈ B.coins.support, ∀ out, B.run r = OracleComp.done out →
        (out.1.1 : List Bool).length = (out.1.2 : List Bool).length) →
      advantage (cpaExp (identityCipher zeroOrDoubleZero) B false)
        (cpaExp (identityCipher zeroOrDoubleZero) B true) = 0) ∧
    (∀ {R : Type w} (coins : PMF R) (H : Type u) (T : Type v) [DecidableEq T],
      SemanticallySecure (oneTimePKE (identityCipher zeroOrDoubleZero))
        (fun m => (m : List Bool).length) coins H T 0) ∧
    winProb (mrExp (identityCipher zeroOrDoubleZero) (echo zeroOrDoubleZero)) =
      (Fintype.card zeroOrDoubleZero : ℝ)⁻¹ + 1 / 2

end Cslib.Crypto.SymmetricKey.MessageRecovery

end
