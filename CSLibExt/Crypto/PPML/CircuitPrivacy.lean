/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.PublicKey.HomomorphicEvaluation
public import MathlibExt.Probability.TotalVariationDistance

/-!
# Statistical circuit privacy of homomorphic evaluation

A homomorphic encryption scheme is circuit private for a class of circuits when evaluating an
admitted circuit on fresh ciphertexts gives a ciphertext distributed almost like a fresh encryption
of the circuit's output. The evaluated ciphertext then reveals almost nothing about the circuit
beyond its output, even to the holder of the secret key (Gentry, Definition 2.1.6).

`CircuitPrivate E allowed` states this for a family `E n` of public-key schemes with homomorphic
evaluation, indexed by the security parameter `n`, and the circuits `allowed n t` admitted at each
parameter: one negligible bound `ε` serves, at each parameter `n`, every generated key pair, every
admitted circuit and every tuple of fresh input ciphertexts, and bounds the total variation distance
between a fresh encryption of the circuit's output and the evaluation.

## Implementation notes

* The key pair, the circuit and the input ciphertexts are fixed, not random; only the coins of
  encryption and evaluation are.
* One negligible bound serves every key pair, admitted circuit and input ciphertext at each
  parameter, so the circuit may vary with the parameter. This is the convention of
  `Cslib.Crypto.Homomorphic.Correct`.
* Gentry also requires correctness for the class. It is not a clause of this definition, but it
  follows from it with the same bound in the reading `Cslib.Crypto.Homomorphic.Correct`, and so in
  `Cslib.Crypto.Homomorphic.FixedCircuitCorrect`: fresh ciphertexts always decrypt correctly
  (`Scheme.fresh_correct`), so the ciphertexts that decrypt wrongly have probability zero under a
  fresh encryption, and at most the total variation distance under the evaluation. The tests check
  this.
* The distributions are compared under the discrete σ-algebra on ciphertexts, for which the total
  variation distance of two probability mass functions is their statistical distance.

## References

* [C. Gentry, *A Fully Homomorphic Encryption Scheme* (§2.1, Definitions 2.1.1 and 2.1.6,
  printed pp. 28–29)][gentry2009thesis]
-/

@[expose] public section

namespace Cslib.Crypto.PPML.CircuitPrivacy

open Cslib.Circuits Cslib.Crypto.Framework Cslib.Crypto.Homomorphic
  MathlibExt.Probability.TotalVariationDistance

variable {σ : Signature} {A : ℕ → Spaces σ}

/-- **Statistical circuit privacy of homomorphic evaluation.** Fix a signature of gates. For each
security parameter $n \in \mathbb N$, fix sets of messages, secret keys and ciphertexts and an
interpretation of each gate as an operation on messages, and let $E_n$ be a homomorphic encryption
scheme over them: a public-key encryption scheme, with a set of public keys, a key generation
that is a probability distribution on key pairs $(pk,sk)$, a randomized encryption and a
decryption that returns a message or rejects, in which every fresh encryption of a message
decrypts to that message; together with a randomized evaluator that sends a public key $pk$, a
circuit $C$ with $t$ inputs and one output and ciphertexts $\psi_1,\dots,\psi_t$ to a probability
distribution $\mathrm{Eval}_n(pk,C,\psi_1,\dots,\psi_t)$ on ciphertexts. For each $t$, let
$\mathcal C_{n,t}$ be a set of circuits with $t$ inputs and one output, those admitted at $n$.
Then $E$ is *circuit private* for $\mathcal C$ when there is a function
$\varepsilon : \mathbb N \to \mathbb R$ such that, for every natural number $k$,
$\varepsilon(n) \le n^{-k}$ for all large $n$, and such that, for every $n$, every key pair
$(pk,sk)$ that key generation of $E_n$ can output, every $t$, every circuit
$C \in \mathcal C_{n,t}$, all messages $\pi_1,\dots,\pi_t$ and all ciphertexts
$\psi_1,\dots,\psi_t$ with each $\psi_i$ a possible encryption of $\pi_i$ under $pk$, the total
variation distance between the encryption of $C(\pi_1,\dots,\pi_t)$ under $pk$ and
$\mathrm{Eval}_n(pk,C,\psi_1,\dots,\psi_t)$ is at most $\varepsilon(n)$. Here
$C(\pi_1,\dots,\pi_t)$ is the message at the output of $C$ when its inputs carry
$\pi_1,\dots,\pi_t$ and each gate applies its operation on messages.

The key pair, the circuit and the input ciphertexts are fixed; the distributions are over the coins
of encryption and evaluation only. One bound $\varepsilon$ serves every key pair, admitted circuit
and input ciphertext at each $n$. The total variation distance of two distributions $P$ and $Q$
on ciphertexts is $\sup_B |P(B) - Q(B)|$ over all sets $B$ of ciphertexts, their statistical
distance.

Source: [C. Gentry, *A Fully Homomorphic Encryption Scheme* (Definition 2.1.6,
p. 29)][gentry2009thesis], stated there together with correctness of evaluation. -/
def CircuitPrivate (E : (n : ℕ) → Scheme (A n)) (allowed : ℕ → (t : ℕ) → Set (Circuit σ t 1)) :
    Prop :=
  ∃ ε : ℕ → ℝ, NegligibleAdv ε ∧ ∀ n, ∀ kp ∈ (E n).pke.gen.support, ∀ t, ∀ c ∈ allowed n t,
    ∀ (m : Fin t → (A n).Message) (x : Fin t → (A n).Ciphertext),
      (∀ i, x i ∈ ((E n).pke.enc kp.1 (m i)).support) →
      letI : MeasurableSpace (A n).Ciphertext := ⊤
      totalVariationDist ((E n).pke.enc kp.1 (c.eval (A n).gates m 0)).toMeasure
        ((E n).evaluate kp.1 c x).toMeasure ≤ ε n

end Cslib.Crypto.PPML.CircuitPrivacy
