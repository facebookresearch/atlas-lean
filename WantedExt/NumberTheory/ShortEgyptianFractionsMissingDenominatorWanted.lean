/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.NumberTheory.ShortEgyptianFractions
public import MathlibExt.NumberTheory.ShortEgyptianFractions.LeastMissingDenominator

namespace EgyptianFraction

/-- **The least denominator missing from exact-length expansions.** Let `D(k)` be
`exactExpansionDenominators k`: the natural numbers at least `2` occurring in strictly
increasing positive `k`-tuples with rational reciprocal sum `1`. Let `v(k)` be
`leastMissingDenominator k`, the natural infimum of the numbers at least `2` outside `D(k)`.
For every natural `k`, `D(k)` is finite, a missing denominator exists, `2 ≤ v(k)`,
`v(k) ∉ D(k)`, and every `m` with `2 ≤ m < v(k)` belongs to `D(k)`.
For `1 ≤ k`, we have `v(k) ≤ 1 + k ^ (2 ^ (k - 1))`.

Source: OpenAI,
[`missing_denominator_semantics`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/EgyptianFractions.lean#L98-L106). -/
public theorem_wanted least_missing_denominator_semantics (k : ℕ) :
    (exactExpansionDenominators k).Finite ∧
    (Set.Ici 2 \ exactExpansionDenominators k).Nonempty ∧
    2 ≤ leastMissingDenominator k ∧ leastMissingDenominator k ∉ exactExpansionDenominators k ∧
    (∀ m : ℕ, 2 ≤ m → m < leastMissingDenominator k → m ∈ exactExpansionDenominators k) ∧
    (1 ≤ k → leastMissingDenominator k ≤ 1 + k ^ (2 ^ (k - 1)))

end EgyptianFraction
