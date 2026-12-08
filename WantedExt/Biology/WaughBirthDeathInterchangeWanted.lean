/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.BranchingProcess.LinearBirthDeathTransition

/-! # Waugh's birth–death interchange symmetry

The transition probabilities of the linear birth–death process are those of
`MathlibExt.Probability.LinearBirthDeath.transitionProb`. -/

@[expose] public section

namespace WantedExt.Biology.WaughBirthDeathInterchangeWanted

open MathlibExt.Probability.LinearBirthDeath

/-- **Waugh's birth–death interchange symmetry (Waugh 1958; Stadler–Steel
Theorem 1).** For a linear birth–death process with per-capita birth rate
`lam ≥ 0` and death rate `mu ≥ 0`, write `p_{n,m}(t ∣ lam, mu)` for the probability
that the process started from `n` individuals has `m` individuals after time `t`.
The diagonal transition probabilities are unchanged when the two rates are swapped:
`p_{n,n}(t ∣ lam, mu) = p_{n,n}(t ∣ mu, lam)` for every `n ≥ 1` and `t ≥ 0`. More
generally, `lamⁿ muᵐ p_{n,m}(t ∣ lam, mu) = muⁿ lamᵐ p_{n,m}(t ∣ mu, lam)` for every
`m` and `n ≥ 1`. In particular, the `n = 1` diagonal case says one individual's
chance of having exactly one descendant after time `t` is the same under
`(lam, mu)` as under `(mu, lam)`.

Source: T. Stadler and M. Steel, "Swapping birth and death: symmetries and
transformations in phylodynamic models", Systematic Biology 68(5) (2019)
852–858, https://doi.org/10.1093/sysbio/syz039, PMCID PMC6701459, Theorem 1. -/
public theorem_wanted waugh_birth_death_interchange (lam mu t : ℝ) (n m : ℕ)
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (ht : 0 ≤ t) (hn : 1 ≤ n) :
    transitionProb lam mu t n n = transitionProb mu lam t n n ∧
    lam ^ n * mu ^ m * transitionProb lam mu t n m =
      mu ^ n * lam ^ m * transitionProb mu lam t n m

end WantedExt.Biology.WaughBirthDeathInterchangeWanted
