/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Sets with pairwise least common multiples at most N (Erdős Problem 441)

Erdős Problem 441: let `N ≥ 1`. What is the size of the largest `A ⊆ {1, …, N}` with `lcm(a, b) ≤ N`
for all `a, b ∈ A`? Is it attained by all integers in `[1, (N/2)^{1/2}]` together with all even
integers in `[(N/2)^{1/2}, (2N)^{1/2}]`?
-/

module

public import MathlibExt.NumberTheory.ErdosConstructionExcess

@[expose] public section

namespace MathlibExt.NumberTheory.ErdosConstructionExcessErdosProblem441Wanted

/-!
Source: T. F. Bloom, Erdős Problems, Problem #441, https://www.erdosproblems.com/441 (status
DISPROVED (LEAN)). UnsolvedMath record UM-30006872 (`EP-441`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.

The target is Chen and Dai's Theorem 1 (ii), the result erdosproblems.com/441 cites against the
second question, as the paper states it: `R₁(N) ≥ loc N - 2` for infinitely many positive integers
`N`, written `|B_N| + loc N ≤ |C_N| + 2`. Here `B_N` is Erdős's construction, `C_N` a largest set
containing `B_N` with every pairwise least common multiple at most `N`, `R₁(N) = |C_N| - |B_N|`, and
`loc x` the number of iterated natural logarithms that bring `x` into `[0, 1)`. As only finitely
many `N` have `loc N ≤ k`, the statement makes `R₁` unbounded, and the largest admissible set (of
size at least `|C_N|`) exceeds the construction by at least `loc N - 2` for infinitely many `N`; the
page quotes this bound without the `- 2`. The first question (the size of the largest set) is not
stated. The yes/no question alone has an elementary negative answer: for `N = 2b² - 1` with `b ≥ 3`
odd, adding `b` to the construction keeps every pairwise lcm at most `N`.

Sets are subsets of `{1, …, N}` with `lcm(a, b) ≤ N` for all `a, b`, `a = b` included; for `N ≥ 2`,
`1 ∈ B_N` forces every element of a set containing `B_N` to be at most `N`, so these are Chen and
Dai's sets. The construction is the filter `2a² ≤ N ∨ (2 ∣ a ∧ a² ≤ 2N)` of `{1, …, N}`. Compared
with the formal-conjectures statement `erdos_441.variants.chen_dai_infinitely_often`, which bounds
the overall maximum instead of `|C_N|` (no code imported).
-/

end MathlibExt.NumberTheory.ErdosConstructionExcessErdosProblem441Wanted
