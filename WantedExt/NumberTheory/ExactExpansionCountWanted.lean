/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Set.Card
public import MathlibExt.NumberTheory.ShortEgyptianFractions

@[expose] public section

open scoped BigOperators

namespace EgyptianFraction

/-- **Finiteness and an upper bound for the exact expansion count.** For every natural number
$k$, the set of strictly increasing $k$-tuples of positive integer denominators whose reciprocal
sum in $\mathbb Q$ equals $1$ is finite and has cardinality at most $k^{2^k-1}$.
The case $k=0$ is included: there is no empty expansion of $1$, and the bound is $0^0=1$.

Source: [OpenAI, `OAI.Problem337.one_expansions_finite_and_bounded`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/EgyptianFractions.lean#L64-L70). -/
public theorem_wanted one_expansions_finite_and_bounded (k : ℕ) :
    let E : Set (Fin k → ℕ) := {d | (∀ i, 1 ≤ d i) ∧ StrictMono d ∧ (∑ i, (1 : ℚ) / d i) = 1}
    E.Finite ∧ E.ncard ≤ k ^ (2 ^ k - 1)

end EgyptianFraction
