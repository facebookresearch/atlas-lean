# Testing unit-additivity by adding one or by finite sums

Let $R$ be a nonzero commutative ring with identity. The following conditions are equivalent:

- $R$ is unit-additive.
- For each unit $u$, the element $1+u$ is a unit or is nilpotent.
- Every sum of a finite list of units in $R$ is a unit or is nilpotent.

## Depends on

- [Unit-additive rings](unit-additive.md)

## Proof depends on

- [Unit: an element with a two-sided inverse](../../../GroupTheory/semigroups-and-monoids/ring-unit.md)
- [Reading route: core graduate commutative algebra](../../../RingTheory/ideals-and-constructions/core-commutative-algebra-reading-route.md), §1, for the nilradical as the ideal of nilpotent elements.

## Expansion

For the test with one, divide one summand by the other and then multiply back by a unit. To pass to finite sums, distinguish the two possible outcomes at each addition; adding a nilpotent to a unit preserves invertibility.

## Sources

- N. Epstein and J. Shapiro, [*Rings where a non-nilpotent sum of units is a unit*](https://arxiv.org/pdf/2307.11036v6), Journal of Algebra 672 (2025), 120–144; arXiv:2307.11036v6, Proposition 2.1(1), (2), (5), pp. 3–4.
