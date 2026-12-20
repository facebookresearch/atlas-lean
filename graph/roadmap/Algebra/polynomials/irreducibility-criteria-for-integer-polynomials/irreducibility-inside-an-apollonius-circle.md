# An irreducibility test from two integer values and an Apollonius circle

Let $f\in\mathbb Z[X]$ be nonconstant, and choose $a,b\in\mathbb Z$ with $0<|f(a)|<|f(b)|$. For $u\in\{a,b\}$ let $D_u$ consist of the integer divisors $d$ of $f(u)$ satisfying

$$
\gcd\!\left(d,\frac{f(u)}{d}\right)\mid \gcd\bigl(f(u),f'(u)\bigr).
$$

These are the **admissible divisors** at $u$; $f'$ denotes the formal derivative, and integer gcds are taken nonnegative. Define

$$
q=\max\left\{\frac{d_2}{d_1}: d_1\in D_a,\ d_2\in D_b,\ \frac{d_2}{d_1}\le \sqrt{\frac{|f(b)|}{|f(a)|}}\right\}.
$$

Suppose $q>1$. If every complex zero $z$ of $f$ satisfies

$$
|b-z|>q\,|a-z|,
$$

then $f$ is irreducible in $\mathbb Q[X]$. The strict inequality selects the interior of the Apollonius circle with boundary $|b-z|=q|a-z|$.

## Depends on

- [Polynomials in one variable over a semiring](../univariate-polynomial-arithmetic/polynomial-ring.md), here over the integers and the rationals.
- [The greatest common divisor generates the two-element ideal](../../../RingTheory/factorization-domains/euclidean-domains/gcd-generates-pair.md), for the divisibility characterization of a gcd used in the definition of $D_u$.
- [Hasse differentiation of order $k$](../univariate-polynomial-arithmetic/hasse-derivatives-and-taylor-expansion/definition.md), at order one for the formal derivative in the admissibility test.
- [Circle of Apollonius](../../../Geometry/euclidean-geometry/spheres/radical-axes-and-coaxal-circles/circle-of-apollonius.md), taking the two points in that page's order to be $b,a$, respectively.
- [Irreducible elements in a monoid](../../divisibility-and-gcd/irreducible-elements.md), applied to multiplication in $\mathbb Q[X]$.
- [Admissible divisors of a polynomial value](admissible-divisors-of-a-polynomial-value.md)
- [Threshold for ratios of admissible divisors](threshold-for-admissible-divisor-ratios.md)

## Proof depends on

- Undergraduate ring theory: a reading guide, §8: Gauss's lemma applied to the primitive part permits the positive-degree integer factors used in the proof.
- [The product rule for Hasse differentiation](../univariate-polynomial-arithmetic/hasse-derivatives-and-taylor-expansion/product-rule.md), at order one: the proof tests the values of each putative factor against the admissibility condition (v1, p. 8).
- [Nonconstant complex polynomials have a root](../../zeros-of-polynomials/real-rooted-polynomials/roots-ne-zero-of-nat-degree-pos.md), for factorization into linear factors over $\mathbb C$ in the comparison of root distances (v1, pp. 8–9, (5)–(6)).
- [Gauss's lemma: a factorization over the field of fractions gives one over the ring](../../../RingTheory/factorization-domains/factorization-in-polynomial-rings/gauss-lemma-factorization.md)
- [A root with a small distance ratio](a-root-with-small-distance-ratio.md)

## Expansion

Formalize the admissible-divisor maximum and the strict root-distance test of Theorem 1.2(i).

## Sources

- Anca Iuliana Bonciocat, Nicolae Ciprian Bonciocat, Yann Bugeaud and Mihai Cipu, [*Apollonius circles and irreducibility criteria for polynomials*](https://doi.org/10.1016/j.indag.2021.09.008), *Indagationes Mathematicae* **33** (2022), no. 2, 421–439. Locators for [arXiv:2103.15479v1](https://arxiv.org/pdf/2103.15479v1): Definition 1.1 and (1), p. 3; the circle (2), the maximum (3) and Theorem 1.2(i), p. 4; proof in §2, pp. 8–9.
