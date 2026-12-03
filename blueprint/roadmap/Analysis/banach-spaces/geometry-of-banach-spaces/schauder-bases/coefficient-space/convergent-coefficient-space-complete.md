# Completeness of the coefficient space

The normed coefficient space A_e is complete when E is Banach.

## Proof sketch

A Cauchy sequence in A_e is Cauchy in each coefficient by the coordinate estimate. Take coefficient limits. Every finite prefix is the limit of the corresponding prefixes; their differences are uniformly bounded by the A_e-Cauchy bounds. Approximation by one convergent coefficient sequence makes the limiting prefixes Cauchy in E, so the limit belongs to A_e and convergence occurs in its supremum norm.

## Depends on

- [The space of convergent basis coefficients](convergent-coefficient-space.md)

## Sources

- The mathlib community, Mathlib at fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/MetricSpace/Cauchy.lean), Cauchy-sequence completeness.
- S. J. Szarek, A Banach space without a basis which has the bounded approximation property, Acta Mathematica159 (1987),81–98 — [source edition](https://doi.org/10.1007/BF02392555), Basis definition, printed p81.
