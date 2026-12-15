# Irreducibility of unit trinomials

A polynomial $f\in\mathbb Z[X]$ is a **unit trinomial** if there are nonnegative integers $k<m<n$ and signs $u,v,w\in\{-1,1\}$ such that

$$f=uX^k+vX^m+wX^n.$$

The first exponent need not be zero. The word “unit” refers to the coefficients, not to invertibility of $f$ in the polynomial ring.

## Idea

For a trinomial, the locations of the three terms matter as well as their unit coefficients. Reflecting its support interchanges the outer exponents and clarifies when reciprocal factors can occur.

Related reading: [Smyth's polynomial](../../../../NumberTheory/heights-mahler-measure/lehmer-s-mahler-measure-problem/smyth-polynomial.md), [Size of the Perrin numbers at negative indices](../../../../NumberTheory/linear-recurrences/diophantine-recurrences/perrin-numbers-that-are-perrin-squares/perrin-neg-abs-bounds.md).

## Statements

- [Integer trinomials with unit coefficients](unit-coefficients.md)
- [Recognizing a unit trinomial from its support](support-test.md) — characterizes a unit trinomial by its support and coefficients.
- [The mirror of a trinomial keeps its outer exponents](reflected-exponents.md) — locates the three terms after reflection.
- [Detecting three signed terms in a mirror product](midpoint-test.md) — detects the symmetric placement of the middle exponent.
- [An irreducibility test using common divisors with the mirror](common-divisors.md) — turns a common-divisor obstruction into an irreducibility test.
- [An irreducibility test using common complex roots with the mirror](common-complex-roots.md) — gives a sufficient test using roots over the complex numbers.
- [Irreducibility of the Selmer family over the integers](selmer-over-the-integers.md) — applies the criterion to the Selmer family over the integers.
- [Irreducibility of the Selmer family over the rationals](selmer-over-the-rationals.md) — transfers the conclusion for the same family to the rationals.

## Sources

- Ernst S. Selmer, [*On the irreducibility of certain trinomials*](https://doi.org/10.7146/math.scand.a-10478), *Math. Scand.* 4 (1956), §1, p. 287 and (1.5), p. 288; Theorem 1, pp. 289–290, for the trinomial family over the rationals with $n\geq2$.
- Keith Conrad, [*Irreducibility of $x^n-x-1$*](https://kconrad.math.uconn.edu/blurbs/ringtheory/irredselmerpoly.pdf), PDF dated 10 August 2026, Theorem 1.1 and §2, pp. 1–3; Appendix A, Theorem A.1, p. 3, for the specified monic, constant-term-unit case with $1<m<n$ and $2m\ne n$.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [the mirror convention](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Mirror.lean#L35-L38), [the common-divisor criterion](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/UnitTrinomial.lean#L275-L278), [the common-root criterion](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Polynomial/UnitTrinomial.lean#L28-L31), and [the integer and rational Selmer results](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/Selmer.lean#L49-L72).
