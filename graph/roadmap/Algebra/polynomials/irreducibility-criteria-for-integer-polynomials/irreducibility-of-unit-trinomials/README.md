# Irreducibility of unit trinomials

Three integer coefficients of absolute value one give a sparse polynomial whose factors can be tested against a reflected copy. For a polynomial with a factor of $X$, take care about where the reflection starts: the mirror retains the least supported exponent, whereas the ordinary reversal need not. The final application treats $X^n-X-1$ uniformly, including the boundary case that is not a trinomial.

## The three terms and their mirror

- [Integer trinomials with unit coefficients](unit-coefficients.md)
- [Recognizing a unit trinomial from its support](support-test.md)
- [The mirror of a trinomial keeps its outer exponents](reflected-exponents.md)
- [Detecting three signed terms in a mirror product](midpoint-test.md)

## Irreducibility tests

- [An irreducibility test using common divisors with the mirror](common-divisors.md)
- [An irreducibility test using common complex roots with the mirror](common-complex-roots.md)

## The Selmer family

- [Irreducibility of the Selmer family over the integers](selmer-over-the-integers.md)
- [Irreducibility of the Selmer family over the rationals](selmer-over-the-rationals.md)

## Related results

- [Reversing the coefficients of a polynomial](https://github.com/facebookresearch/atlas-lean/blob/c7fa5a11d4c34625bbbbfd0a03c5458f5d6c2782/graph/roadmap/Algebra/polynomials/univariate-polynomial-arithmetic/reversal-and-reciprocal-polynomials/coefficient-reversal.md), for reversal through the top degree.
- [Smyth's polynomial](../../../../NumberTheory/heights-mahler-measure/lehmer-s-mahler-measure-problem/smyth-polynomial.md) and [Smyth's theorem for nonreciprocal polynomials](../../../../NumberTheory/heights-mahler-measure/lehmer-s-mahler-measure-problem/smyth1971-nonreciprocal-wanted.md), for the cubic member in the study of Mahler measure.
- [Discriminants of power bases](https://github.com/facebookresearch/atlas-lean/blob/49b7f1874ec7f41e67cf7b1af9ed734d99a0ec5a/graph/roadmap/RingTheory/algebras-and-differentials/norm-and-trace-of-algebras/discriminants-of-power-bases/README.md), for the power-basis discriminant example involving that cubic.
- [Size of the Perrin numbers at negative indices](../../../../NumberTheory/linear-recurrences/diophantine-recurrences/perrin-numbers-that-are-perrin-squares/perrin-neg-abs-bounds.md), for a recurrence involving its real root.

## Sources

- Ernst S. Selmer, [*On the irreducibility of certain trinomials*](https://doi.org/10.7146/math.scand.a-10478), *Math. Scand.* 4 (1956), §1, p. 287 and (1.5), p. 288; Theorem 1, pp. 289–290, for the trinomial family over the rationals with $n\geq2$.
- Keith Conrad, [*Irreducibility of $x^n-x-1$*](https://kconrad.math.uconn.edu/blurbs/ringtheory/irredselmerpoly.pdf), PDF dated 10 August 2026, Theorem 1.1 and §2, pp. 1–3; Appendix A, Theorem A.1, p. 3, for the specified monic, constant-term-unit case with $1<m<n$ and $2m\ne n$.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [the mirror convention](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Mirror.lean#L35-L38), [the common-divisor criterion](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/UnitTrinomial.lean#L275-L278), [the common-root criterion](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Polynomial/UnitTrinomial.lean#L28-L31), and [the integer and rational Selmer results](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/Selmer.lean#L49-L72).
