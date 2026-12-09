/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.Framework.LazySampling
public import CSLibExt.Crypto.Framework.IdenticalUntilBad

/-!
# Fundamental lemma of game playing for stateful oracle handlers

An oracle program with private coins run against two handlers identical until bad
has identical good-outcome masses, the usual distinguishing bound, and equal bad
probabilities.
-/

@[expose] public section

namespace Cslib.Crypto.Framework

/-- **Running an oracle program with private coins against a stateful handler.**
Run an oracle program with private coins against a stateful handler from `σ0`:
sample `r` from `coins`, then run `A r` with `LazySampling.runState`. -/
noncomputable def runCoinsStateful {σ X Y α R : Type*} (H : σ → X → PMF (Y × σ))
    (coins : PMF R) (A : R → OracleComp X Y α) (σ0 : σ) : PMF (α × σ) :=
  coins.bind fun r => LazySampling.runState H (A r) σ0

/-- **Fundamental lemma of game playing for stateful oracle handlers.** Let `H₁` and `H₂`
be stateful handlers identical until bad (`LazySampling.IdenticalUntilBad`), and let `A`
be any oracle program with private coins, run from a good initial state `σ0`. Then for
every output `x` and every good final state `s`, the two runs assign the same mass to
`(x, s)`. Consequently, for every event `E` on outputs, the difference of the two
output-event probabilities is at most the probability that the first run ends in a bad
state, and the two bad-event probabilities coincide.

The state, query, answer and coin types need not be finite, and `Bad` is any set of
states.

Sources: M. Bellare and P. Rogaway, "The Security of Triple Encryption and a Framework
for Code-Based Game-Playing Proofs", Advances in Cryptology (EUROCRYPT 2006), LNCS 4004,
2006; V. Shoup, "Sequences of Games: A Tool for Taming Complexity in Security Proofs",
IACR Cryptology ePrint Archive, Report 2004/332, 2004; D. Boneh and V. Shoup,
"A Graduate Course in Applied Cryptography", draft textbook, version 0.6, 2023. -/
theorem_wanted fundamentalLemmaGamePlaying {σ X Y α R : Type*} (Bad : Set σ)
    (H₁ H₂ : σ → X → PMF (Y × σ))
    (hIdent : LazySampling.IdenticalUntilBad Bad H₁ H₂) (σ0 : σ) (hσ0 : σ0 ∉ Bad)
    (coins : PMF R) (A : R → OracleComp X Y α) :
    (∀ x s, s ∉ Bad →
      (runCoinsStateful H₁ coins A σ0) (x, s) =
        (runCoinsStateful H₂ coins A σ0) (x, s)) ∧
    (∀ E : Set α,
      |((runCoinsStateful H₁ coins A σ0).toOuterMeasure {p | p.1 ∈ E}).toReal -
        ((runCoinsStateful H₂ coins A σ0).toOuterMeasure {p | p.1 ∈ E}).toReal| ≤
        ((runCoinsStateful H₁ coins A σ0).toOuterMeasure {p | p.2 ∈ Bad}).toReal) ∧
    (((runCoinsStateful H₁ coins A σ0).toOuterMeasure {p | p.2 ∈ Bad}).toReal =
      ((runCoinsStateful H₂ coins A σ0).toOuterMeasure {p | p.2 ∈ Bad}).toReal)

end Cslib.Crypto.Framework
