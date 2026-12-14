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
* Gentry also requires correctness for the class. It is a separate condition, in either of the
  readings `Cslib.Crypto.Homomorphic.Correct` and `Cslib.Crypto.Homomorphic.FixedCircuitCorrect`,
  and is not part of this definition.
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

/-- **Statistical circuit privacy of homomorphic evaluation.** For each security parameter $n$,
let `E n` be a public-key encryption scheme `(E n).pke` with a randomized homomorphic evaluator
`(E n).evaluate`, and let `allowed n t` be the circuits with $t$ inputs and one output admitted
at $n$. Then `E` is *circuit private* for `allowed` when there is a negligible $\varepsilon$ such
that, for every $n$, every key pair $(pk,sk)$ in the support of `(E n).pke.gen`, every $t$, every
circuit $C$ in `allowed n t`, every messages $\pi_1,\dots,\pi_t$ and every ciphertexts
$\psi_1,\dots,\psi_t$ with each $\psi_i$ in the support of the encryption of $\pi_i$ under $pk$,
the total variation distance between the encryption of $C(\pi_1,\dots,\pi_t)$ under $pk$ and the
evaluation of $C$ on $(\psi_1,\dots,\psi_t)$ under $pk$ is at most $\varepsilon(n)$.

The key pair, the circuit and the input ciphertexts are fixed; the distributions are over the coins
of encryption and evaluation only. One negligible bound serves every key pair, admitted circuit and
input ciphertext at each $n$. The total variation distance is taken over all sets of ciphertexts,
so it is the statistical distance. Correctness of evaluation, which Gentry also requires, is not
part of this definition.

Source: [C. Gentry, *A Fully Homomorphic Encryption Scheme* (Definition 2.1.6,
p. 29)][gentry2009thesis]. -/
def CircuitPrivate (E : (n : ℕ) → Scheme (A n)) (allowed : ℕ → (t : ℕ) → Set (Circuit σ t 1)) :
    Prop :=
  ∃ ε : ℕ → ℝ, NegligibleAdv ε ∧ ∀ n, ∀ kp ∈ (E n).pke.gen.support, ∀ t, ∀ c ∈ allowed n t,
    ∀ (m : Fin t → (A n).Message) (x : Fin t → (A n).Ciphertext),
      (∀ i, x i ∈ ((E n).pke.enc kp.1 (m i)).support) →
      letI : MeasurableSpace (A n).Ciphertext := ⊤
      totalVariationDist ((E n).pke.enc kp.1 (c.eval (A n).gates m 0)).toMeasure
        ((E n).evaluate kp.1 c x).toMeasure ≤ ε n

end Cslib.Crypto.PPML.CircuitPrivacy
