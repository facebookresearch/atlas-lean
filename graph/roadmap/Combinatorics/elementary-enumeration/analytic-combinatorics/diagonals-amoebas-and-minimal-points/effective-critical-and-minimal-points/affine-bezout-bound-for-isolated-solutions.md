# Affine Bézout bound for isolated complex solutions

Let $n\ge1$ be an integer and let $f_1,\ldots,f_n\in\mathbb C[x_1,\ldots,x_n]$ be nonconstant polynomials. Write $D_i$ for the total degree of $f_i$, the largest sum of exponents of a monomial with nonzero coefficient. Put

$$
Z=\{x\in\mathbb C^n:f_i(x)=0\text{ for }1\le i\le n\}.
$$

A point $p\in Z$ is isolated if some open Euclidean ball about $p$ of positive radius meets $Z$ only at $p$. The number of distinct isolated points of $Z$ is at most $D_1\cdots D_n$. There is no assumption that $Z$ itself is finite.

## Depends on

- [Multivariate polynomials over a commutative semiring](../../../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/polynomials-with-an-arbitrary-variable-set.md)
- [Open ball in a pseudometric space](../../../../../Topology/metric-spaces/metric-open-ball.md)

## Expansion

Separate the deformation to a system with a known root count from the control of isolated roots under perturbation, following the deformation approach mentioned after Theorem 4.2. The argument must allow nonisolated components and cannot assume that the homogenized system has finite intersection.

## Sources

- Jan Verschelde, [*Analytic Symbolic Computation*, MCS 563, Lecture 1](https://homepages.math.uic.edu/~jan/mcs563s14/lec01.pdf), University of Illinois at Chicago, 13 January 2014, §1, p. 1 (complex coefficients), §3, p. 4 (isolation), and §4, pp. 4–5, especially Theorem 4.2 (the product bound, even with multiplicities).
- Stephen Melczer, [*An Invitation to Analytic Combinatorics: From One to Several Variables*](https://melczer.ca/files/Melczer-SubmittedManuscript.pdf), Springer (2021), read in the September 2020 submitted manuscript, §5.2, proof of Lemma 5.6, p. 212 (use of the bound on isolated solutions). The reference there is P. Bürgisser, M. Clausen and M. A. Shokrollahi, *Algebraic Complexity Theory*, Springer (1997), Theorem 8.2 (not read; unverified).

## Related topics

- [Bézout's theorem (with multiplicity)](../../../../../AlgebraicGeometry/varieties-and-projective-geometry/degrees-intersections-and-resultants/b-zout-s-theorem/bezout-multiplicity.md)
