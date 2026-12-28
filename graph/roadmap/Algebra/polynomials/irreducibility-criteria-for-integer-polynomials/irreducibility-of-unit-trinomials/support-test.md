# Recognizing a unit trinomial from its support

For $f\in\mathbb Z[X]$, let $S$ be the set of exponents having nonzero coefficient. Then $f$ is a unit trinomial if and only if $|S|=3$ and $[X^j]f$ belongs to $\{-1,1\}$ for each $j\in S$. This test does not require a choice of ordering of the three terms in advance.

## Related results

- [Integer trinomials with unit coefficients](unit-coefficients.md)

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.isUnitTrinomial_iff](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/UnitTrinomial.lean#L163 "Polynomial.isUnitTrinomial_iff").
