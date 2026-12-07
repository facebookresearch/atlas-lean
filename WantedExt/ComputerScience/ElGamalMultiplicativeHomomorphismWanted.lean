/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.PublicKey.ElGamalCPA
public import MathlibExt.Computability.Complexity

@[expose] public section

namespace Cslib.Crypto.PublicKey.ElGamal

open Computability MetaMathlibExt.ComplexityTheory

/-- Encode an indexed value by its unary parameter followed by its payload, using disjoint
alphabet tags as in `Computability.encodingProd`. -/
def indexedEncoding {A : ℕ → Type} {Γ : Type}
    (code : (n : ℕ) → Encoding (A n) Γ) : Encoding (Σ n, A n) (Bool ⊕ Γ) where
  encode a := (unaryEncodingNat.encode a.1).map Sum.inl ++
    ((code a.1).encode a.2).map Sum.inr
  decode input := (unaryEncodingNat.decode (input.filterMap Sum.getLeft?)).bind fun n =>
    ((code n).decode (input.filterMap Sum.getRight?)).map (Sigma.mk n)
  decode_encode a := by
    simp [Function.comp_def, Encoding.decode_encode]

/-- **Multiplicative homomorphism of ElGamal.** Componentwise multiplication of encryptions
under a public key `u` multiplies the messages and adds the randomness in `ZMod q`. For every
honest key pair and supported ciphertexts of `m₁` and `m₂`, their product decrypts to `m₁ * m₂`;
multiplication by an independently sampled fresh encryption of `1` gives exactly the fresh
encryption distribution of `m₁ * m₂`.

The modular-exponent model requires `q ≠ 0`, `g ^ q = 1`, and `u ^ q = 1`; these hold in the
source's cyclic group of order `q`, and honest public keys satisfy the last condition.
For a family of finite commutative groups with specified encodings, uniformly polynomial-time
group multiplication implies uniformly polynomial-time ciphertext multiplication. Both runtime
claims use one machine and one polynomial across all unary parameters and are measured in the
total encoded input length. The ciphertext evaluator receives only the parameter and ciphertexts.

Sources: D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6 (2023),
Exercise 11.5 and Exercise 20.2; T. ElGamal, "A Public Key Cryptosystem and a Signature Scheme
Based on Discrete Logarithms", IEEE Transactions on Information Theory 31(4) (1985). -/
theorem_wanted multiplicativeHomomorphism (G : ℕ → Type) [∀ n, CommGroup (G n)]
    [∀ n, Fintype (G n)] (q : ℕ → ℕ) [∀ n, NeZero (q n)] (g : (n : ℕ) → G n)
    (hg : ∀ n, g n ^ q n = 1) (groupCode : (n : ℕ) → Encoding (G n) Bool)
    (hmul : IsPolyTimeWithEncoding
      (indexedEncoding fun n => encodingProd (groupCode n) (groupCode n))
      (indexedEncoding groupCode)
      (fun a : Σ n, G n × G n => ⟨a.1, a.2.1 * a.2.2⟩)) :
    (let cipherCode := fun n => encodingProd (groupCode n) (groupCode n);
      IsPolyTimeWithEncoding
        (indexedEncoding fun n => encodingProd (cipherCode n) (cipherCode n))
        (indexedEncoding cipherCode)
        (fun a : Σ n, (G n × G n) × (G n × G n) => ⟨a.1, a.2.1 * a.2.2⟩)) ∧
    ∀ n,
      (∀ u : G n, u ^ q n = 1 → ∀ (m₁ m₂ : G n) (β₁ β₂ : ZMod (q n)),
        encrypt (g n) u m₁ β₁ * encrypt (g n) u m₂ β₂ =
          encrypt (g n) u (m₁ * m₂) (β₁ + β₂)) ∧
      (∀ kp ∈ (scheme (q n) (g n)).gen.support, ∀ m₁ m₂ : G n,
        ∀ c₁ ∈ ((scheme (q n) (g n)).enc kp.1 m₁).support,
        ∀ c₂ ∈ ((scheme (q n) (g n)).enc kp.1 m₂).support,
          decrypt kp.2 (c₁ * c₂) = m₁ * m₂ ∧
            ((scheme (q n) (g n)).enc kp.1 1).map (c₁ * c₂ * ·) =
              (scheme (q n) (g n)).enc kp.1 (m₁ * m₂))

end Cslib.Crypto.PublicKey.ElGamal

end
