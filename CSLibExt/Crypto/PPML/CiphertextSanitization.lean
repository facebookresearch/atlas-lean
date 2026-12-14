/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.Asymptotic
public import CSLibExt.Crypto.Framework.Games
public import MathlibExt.Probability.TotalVariationDistance

/-!
# Ciphertext sanitization

A sanitization algorithm for a public-key encryption scheme is a public randomized map on
ciphertexts which, for all but a small fraction of generated key pairs, keeps the message of every
ciphertext that decrypts to one, and sends any two ciphertexts with the same message to nearly the
same distribution, even for an observer who holds the secret key. Applied to the output of a
homomorphic evaluation, it hides how that ciphertext was computed (Ducas and Stehlé).

`IsSanitizer S sanitize` states this for a family `S n` of public-key schemes, indexed by the
security parameter `n`, and a family `sanitize n pk` of randomized maps on ciphertexts:
* *message-preserving*: for a negligible `ν`, with probability at least `1 - ν n` over the key
  pair, every ciphertext that decrypts to a message is sent only to ciphertexts that decrypt to the
  same message;
* *statistically sanitizing*: with probability at least `1 - 2⁻ⁿ` over the key pair, any two
  ciphertexts that decrypt to the same message are sent to distributions at total variation
  distance at most `2⁻ⁿ`.

## Implementation notes

* Decryption may reject (`none`). Both conditions concern only ciphertexts that decrypt to a
  message, and nothing is required of rejected ones. Ducas and Stehlé assume that every ciphertext
  decrypts to a message (their §2.1).
* The two output distributions are compared under the discrete σ-algebra, for which the total
  variation distance of two probability mass functions is their statistical distance (Ducas and
  Stehlé, §2.2).
* The sanitizing bound is the concrete `2⁻ⁿ`, for each key pair and each security parameter, not
  an asymptotic indistinguishability of ensembles.
* Running time is not modeled.

## References

* [L. Ducas and D. Stehlé, *Sanitization of FHE Ciphertexts* (§2.1, §2.2 and
  Definition 3.1)][ducas2016sanitization]
-/

@[expose] public section

namespace Cslib.Crypto.PPML.CiphertextSanitization

open Cslib.Crypto.Framework MathlibExt.Probability.TotalVariationDistance

variable {M PK SK C : ℕ → Type*}

/-- **Ciphertext sanitization.** For each security parameter $n$, let `S n` be a public-key
encryption scheme, with key generation `(S n).gen` and decryption `(S n).dec`, which may reject,
and let `sanitize n pk` be a randomized map on ciphertexts for each public key `pk`. Then
`sanitize` is a *sanitization algorithm* for `S` when it is

* *message-preserving*: there is a negligible $\nu$ such that, for every $n$, with probability at
  least $1-\nu(n)$ over the key pair $(pk,sk)$ drawn from `(S n).gen`, every ciphertext $c$ that
  decrypts under $sk$ to a message $m$ is sent by `sanitize n pk` only to ciphertexts that decrypt
  under $sk$ to $m$; and
* *statistically sanitizing*: for every $n$, with probability at least $1-2^{-n}$ over the key
  pair $(pk,sk)$ drawn from `(S n).gen`, any two ciphertexts $c$ and $c'$ that decrypt under $sk$
  to the same message are sent by `sanitize n pk` to distributions at total variation distance at
  most $2^{-n}$, for that fixed key pair.

The total variation distance is taken over all sets of ciphertexts, so it is the statistical
distance. The bound $2^{-n}$ is concrete, for each key pair and each $n$; it is not an asymptotic
indistinguishability. Ciphertexts that decrypt to no message are unconstrained, and running time
is not modeled.

Source: [L. Ducas and D. Stehlé, *Sanitization of FHE Ciphertexts* (§3,
Definition 3.1)][ducas2016sanitization]. -/
def IsSanitizer (S : (n : ℕ) → PKEScheme (M n) (PK n) (SK n) (C n))
    (sanitize : (n : ℕ) → PK n → C n → PMF (C n)) : Prop :=
  (∃ ν : ℕ → ℝ, NegligibleAdv ν ∧ ∀ n, 1 - ν n ≤ ((S n).gen.toOuterMeasure
      {kp | ∀ c m, (S n).dec kp.2 c = some m →
        ∀ c' ∈ (sanitize n kp.1 c).support, (S n).dec kp.2 c' = some m}).toReal) ∧
  ∀ n, 1 - 1 / 2 ^ n ≤ ((S n).gen.toOuterMeasure
      {kp | ∀ c c' m, (S n).dec kp.2 c = some m → (S n).dec kp.2 c' = some m →
        letI : MeasurableSpace (C n) := ⊤
        totalVariationDist (sanitize n kp.1 c).toMeasure (sanitize n kp.1 c').toMeasure ≤
          1 / 2 ^ n}).toReal

end Cslib.Crypto.PPML.CiphertextSanitization
