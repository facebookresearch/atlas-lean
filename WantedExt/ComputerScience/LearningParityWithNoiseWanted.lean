/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.PublicKey.Assumptions.LWE

/-!
# Learning parity with noise

Wanted distributions and experiments for LPN as learning with errors over `ZMod 2`.
-/

@[expose] public section

namespace Cslib.Crypto.PublicKey.Assumptions

open Cslib.Probability.PMF (uniformOfFintype)
open scoped Matrix NNReal ENNReal

/-- The data specifying learning parity with noise, with arithmetic in `ZMod 2`. The noise law
`noise` gives `1` probability `τ` and `0` probability `1 - τ`. For a fixed secret
`s ∈ (ZMod 2)ⁿ`, `samples n s` is the law of `(A, A s + e)`, where `A` is a uniform
`m n × n` binary matrix and `e` has `m n` independent entries drawn from `noise`. The search
experiment `searchGame n F` is `lweSearchGame noise F`: it draws `A`, a uniform secret and
uniform coins in `S n`, gives the solver `F` the samples and the coins, and tests whether it
returns the secret. The decision advantage `decisionAdvantage n D` is `lweAdvantage noise D`,
the absolute difference between the probabilities that the distinguisher `D` outputs `1` on
`(A, A s + e)` with a uniform secret `s` and on a uniform pair `(A, u)`. The decision
assumption `decisionAssumption` is `DecisionLWE` with modulus `2`, noise law `noise` in every
dimension and the admissible distinguisher families `Admissible`. In the error-secret variant,
`errorSecretSamples n` is the law of `(s, (A, A s + e))` when each coordinate of `s` is drawn
independently from `noise` and the samples are then drawn as in `samples n s`. -/
structure LPN (τ : ℝ≥0) (m : ℕ → ℕ)
    (hm : ∃ p : Polynomial ℕ, ∀ n, m n ≤ p.eval n)
    (S : ℕ → Type*) [∀ n, Fintype (S n)] [∀ n, Nonempty (S n)]
    (Admissible : ((n : ℕ) → Matrix (Fin (m n)) (Fin n) (ZMod 2) →
      (Fin (m n) → ZMod 2) → S n → Bool) → Prop) where
  noise : PMF (ZMod 2)
  noise_one : noise 1 = (τ : ℝ≥0∞)
  noise_zero : noise 0 = ((1 - τ : ℝ≥0) : ℝ≥0∞)
  samples : (n : ℕ) → (Fin n → ZMod 2) →
    PMF (Matrix (Fin (m n)) (Fin n) (ZMod 2) × (Fin (m n) → ZMod 2))
  samples_eq : ∀ n s, samples n s =
    (uniformOfFintype (Matrix (Fin (m n)) (Fin n) (ZMod 2))).bind fun A =>
      (lweErrors noise (m n)).map fun e => (A, A *ᵥ s + e)
  searchGame : (n : ℕ) →
    (Matrix (Fin (m n)) (Fin n) (ZMod 2) → (Fin (m n) → ZMod 2) →
      S n → Fin n → ZMod 2) → PMF Bool
  searchGame_eq : ∀ n F, searchGame n F = lweSearchGame noise F
  decisionAdvantage : (n : ℕ) →
    (Matrix (Fin (m n)) (Fin n) (ZMod 2) → (Fin (m n) → ZMod 2) → S n → Bool) → ℝ
  decisionAdvantage_eq : ∀ n D, decisionAdvantage n D = lweAdvantage noise D
  decisionAssumption : Prop
  decisionAssumption_eq : decisionAssumption =
    DecisionLWE m (fun _ => 2) hm
      ⟨Polynomial.C 2, fun n => by simp⟩ (fun _ => noise) S Admissible
  errorSecretSamples : (n : ℕ) →
    PMF ((Fin n → ZMod 2) ×
      (Matrix (Fin (m n)) (Fin n) (ZMod 2) × (Fin (m n) → ZMod 2)))
  errorSecretSamples_eq : ∀ n, errorSecretSamples n =
    (lweErrors noise n).bind fun s => (samples n s).map fun p => (s, p)

/-- **Learning parity with noise.** For each dimension `n`, a secret `s ∈ 𝔽₂ⁿ` and noise rate
`0 < τ < 1/2`, the sample distribution consists of `m n` independent pairs
`(aᵢ, ⟨aᵢ, s⟩ + eᵢ)`, where each `aᵢ` is uniform and each `eᵢ` is an independent Bernoulli
bit of rate `τ`. Samples are rows of a matrix, and arithmetic is in `ZMod 2`.

Search LPN is the existing `lweSearchGame` at modulus `2` with this noise: it draws the secret
uniformly and tests whether the solver recovers it. The sample count is polynomially bounded
by `hm`. Decision LPN is measured by `lweAdvantage`, comparing these samples with uniform pairs;
its decision assumption is the corresponding instance of `DecisionLWE`. As in that definition,
`Admissible` specifies the intended polynomial-time distinguisher families; the assumption is
vacuous if none are admissible. The coin types `S n` are finite and nonempty.

The error-secret variant independently draws each secret coordinate from the same Bernoulli
law as the errors. `errorSecretSamples` records the secret together with its samples; the
samples given to an algorithm are its second marginal.

Source: A. Blum, M. Furst, M. Kearns and R. J. Lipton, *Cryptographic Primitives Based on Hard
Learning Problems*, Advances in Cryptology — CRYPTO 1993, LNCS 773 (1994); C. Peikert,
*A Decade of Lattice Cryptography*, Foundations and Trends in Theoretical Computer Science
10(4) (2016), Section 4.2.1. -/
def_wanted learningParityWithNoise (τ : ℝ≥0) (hτ_pos : 0 < τ) (hτ_half : τ < 1 / 2)
    (m : ℕ → ℕ) (hm : ∃ p : Polynomial ℕ, ∀ n, m n ≤ p.eval n)
    (S : ℕ → Type*) [∀ n, Fintype (S n)] [∀ n, Nonempty (S n)]
    (Admissible : ((n : ℕ) → Matrix (Fin (m n)) (Fin n) (ZMod 2) →
      (Fin (m n) → ZMod 2) → S n → Bool) → Prop) : LPN τ m hm S Admissible

end Cslib.Crypto.PublicKey.Assumptions
