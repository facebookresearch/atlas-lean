/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.Identification.Sigma
public import Mathlib.Analysis.Asymptotics.SuperpolynomialDecay

@[expose] public section

namespace Cslib.Crypto.Identification.SigmaProtocol

open Cslib.Crypto.Framework

/-- The direct guessing impersonation game: sample a uniform guessed challenge and its
simulated commitment and response, send the commitment, then sample an independent uniform
verifier challenge. Answer with the simulated response when the challenges agree; otherwise
abort. The impersonator receives only the public statement and simulator, with no witness. -/
noncomputable def guessingImpersonationGame {X W K Cm Ch Z : Type*}
    [Fintype Ch] [Nonempty Ch] [DecidableEq Ch] (P : SigmaProtocol X W K Cm Ch Z)
    (sim : X → Ch → PMF (Cm × Z)) (x : X) : PMF Bool :=
  (uniformChallengeSim sim x).bind fun t =>
    (Cslib.Probability.PMF.uniformOfFintype Ch).map fun c =>
      if c = t.2.1 then P.verify x t.1 c t.2.2 else false

/-- **Generic guessing impersonation against Sigma protocols.** For each security parameter
`n`, let `P n` have perfect special honest-verifier zero knowledge with simulator `sim n`.
Assume every output in the support of `sim n (x n) c` is accepting for the prescribed
challenge `c`. The witness-independent guessing impersonator in the direct identification
game succeeds with probability at least `1 / |Ch n|`.

Consequently, if this attack's success probability is negligible (superpolynomially
decaying), the challenge cardinality eventually exceeds every power of the security
parameter. This is a necessary condition for security whenever the guessing impersonator is
admissible; a repeated protocol is covered by taking `Ch n` to be its effective challenge
type. Finite, nonempty challenge types make uniform sampling and the reciprocal well-defined;
finite, nonempty prover coin types are required by `SpecialHVZK`.

Sources: C. P. Schnorr, "Efficient Signature Generation by Smart Cards", Journal of Cryptology
4 (1991), pp. 161–174; T. Attema, R. Cramer and L. Kohl, "A Compressed Σ-Protocol Theory for
Lattices", Advances in Cryptology – CRYPTO 2021, Section 3.3. -/
theorem_wanted guessingImpersonation {X W K Cm Ch Z : ℕ → Type*}
    [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)]
    [∀ n, Fintype (Ch n)] [∀ n, Nonempty (Ch n)] [∀ n, DecidableEq (Ch n)]
    (P : (n : ℕ) → SigmaProtocol (X n) (W n) (K n) (Cm n) (Ch n) (Z n))
    (sim : (n : ℕ) → X n → Ch n → PMF (Cm n × Z n))
    (hZK : ∀ n, (P n).SpecialHVZK (sim n)) (x : (n : ℕ) → X n)
    (haccept : ∀ n c az, az ∈ (sim n (x n) c).support →
      (P n).verify (x n) az.1 c az.2 = true) :
    (∀ n, 1 / (Fintype.card (Ch n) : ℝ) ≤
      winProb ((P n).guessingImpersonationGame (sim n) (x n))) ∧
    (Asymptotics.SuperpolynomialDecay Filter.atTop (fun n : ℕ => (n : ℝ))
        (fun n => winProb ((P n).guessingImpersonationGame (sim n) (x n))) →
      ∀ d : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (n : ℝ) ^ d < Fintype.card (Ch n))

end Cslib.Crypto.Identification.SigmaProtocol

end
