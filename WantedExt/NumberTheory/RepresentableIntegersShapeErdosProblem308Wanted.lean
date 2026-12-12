/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Integers that are sums of distinct unit fractions up to `1/N` (Erdős Problem 308)

Erdős Problem 308: let `N ≥ 1`. What is the smallest integer not representable as a sum of distinct
unit fractions with denominators in `{1, …, N}`? Is the set of representable integers of the shape
`{1, …, m}` for some `m`?
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Rat.Floor
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Lattice.Nat

@[expose] public section

namespace MathlibExt.NumberTheory.RepresentableIntegersShapeErdosProblem308Wanted

/-!
Source: T. F. Bloom, Erdős Problems, Problem #308, https://www.erdosproblems.com/308 (status
PROVED); P. Erdős and R. L. Graham, Old and new problems and results in combinatorial number theory
(1980). UnsolvedMath record UM-30006819 (`EP-308`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

Integers are positive integers. Both questions are stated for all sufficiently large `N`, which is
what Croot's bounds give. The version for every `N ≥ 1` is recorded as open by formal-conjectures
(`erdos_308.variants.all_N`), but erdosproblems.com/308 now links a formal proof that the
representable integers form an initial interval for all `N` (not checked here).
`m_N = ⌊∑_{n ≤ N} 1/n⌋` uses Mathlib's `harmonic`. Compared with the
formal-conjectures statement `ErdosProblems/308.lean` (equivalent to `erdos_308.parts.i` and
`erdos_308.parts.ii`; no code imported).
-/

open Filter

/-- The positive integers that are sums of distinct unit fractions with denominators in
`{1, …, N}`. -/
def representableIntegers (N : ℕ) : Set ℕ :=
  {m | 0 < m ∧ ∃ S ⊆ Finset.Icc 1 N, ∑ n ∈ S, (1 : ℚ) / n = m}

/-- The smallest positive integer that is not such a sum. -/
noncomputable def leastNonRepresentable (N : ℕ) : ℕ :=
  sInf {m | 0 < m ∧ m ∉ representableIntegers N}

/-- Erdős Problem 308, first question: for all large `N` the smallest non-representable positive
integer is `m_N` or `m_N + 1`, where `m_N = ⌊∑_{n ≤ N} 1/n⌋`. -/
def leastNonRepresentableNearHarmonic : Prop :=
  ∀ᶠ N : ℕ in atTop, leastNonRepresentable N = ⌊harmonic N⌋₊ ∨
    leastNonRepresentable N = ⌊harmonic N⌋₊ + 1

/-- Erdős Problem 308, second question: for all large `N` the representable positive integers
form an initial segment `{1, …, m}`. -/
def representableIntegersInitialSegment : Prop :=
  ∀ᶠ N : ℕ in atTop, ∃ m : ℕ, representableIntegers N = Set.Icc 1 m

/--
**The least integer not a sum of distinct unit fractions is near the harmonic sum.**
For all sufficiently large $N$, the least positive integer that is not a sum of distinct unit
fractions $1/n$ with $n \in \{1, \dots, N\}$ is $m_N$ or $m_N + 1$, where
$m_N = \lfloor \sum_{n \le N} 1/n \rfloor$.

It asserts, for all sufficiently large $N$, the proposition [Erdős Problem 308, first question, for
all large N](least-non-representable-near-harmonic.md) (Problem 308 is posed for every $N \ge 1$).

Sources:
- T. F. Bloom, Erdős Problems, Problem #308, https://www.erdosproblems.com/308 (page read 11
  December 2026, in a stored copy of 29 November 2026; records: "This was essentially solved by
  Croot [Cr99] [...]").
- P. Erdős and R. L. Graham, Old and new problems and results in combinatorial number theory
  (1980).
- E. S. Croot III, On some questions of Erdős and Graham about Egyptian fractions, Mathematika
  (1999), 359–372.
-/
public theorem_wanted leastNonRepresentableNearHarmonic_holds : leastNonRepresentableNearHarmonic

/--
**Integers that are sums of distinct unit fractions form an initial segment.**
For all sufficiently large $N$, the positive integers that are sums of distinct unit fractions $1/n$
with $n \in \{1, \dots, N\}$ form an initial segment $\{1, \dots, m\}$.

It asserts, for all sufficiently large $N$, the proposition [Erdős Problem 308, second question,
for all large N](representable-integers-initial-segment.md) (Problem 308 is posed for every
$N \ge 1$).

Sources:
- T. F. Bloom, Erdős Problems, Problem #308, https://www.erdosproblems.com/308 (page read 11
  December 2026, in a stored copy of 29 November 2026; records: "This was essentially solved by
  Croot [Cr99] [...]").
- P. Erdős and R. L. Graham, Old and new problems and results in combinatorial number theory
  (1980).
- E. S. Croot III, On some questions of Erdős and Graham about Egyptian fractions, Mathematika
  (1999), 359–372.
-/
public theorem_wanted representableIntegersInitialSegment_holds :
    representableIntegersInitialSegment

end MathlibExt.NumberTheory.RepresentableIntegersShapeErdosProblem308Wanted
