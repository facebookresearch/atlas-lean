# Number of plane polynomial automorphisms of exact degree

For a prime power $q$ and integer $n\ge 1$, let $p_n$ be the number of $\mathbb F_q$-algebra automorphisms $\varphi$ of $\mathbb F_q[x,y]$ such that the maximum of the total degrees of $\varphi(x)$ and $\varphi(y)$ equals $n$. Count the ordered pairs of formal polynomials, not the functions they induce on $\mathbb F_q^2$.

The degree-one count is

$$
p_1=q^3(q-1)^2(q+1).
$$

For $n>1$ the count is

$$
p_n=\bigl(q(q-1)(q+1)\bigr)^2
\sum_{\substack{k\ge 1,\ n_1\cdots n_k=n\\ n_1,\ldots,n_k>1}}
\left(\frac{q-1}{q}\right)^k q^{n_1+\cdots+n_k}.
$$

The sum runs over ordered lists of integer factors. A list of length one is allowed.

## Depends on

- [The Galois field with pⁿ elements](../../../../FieldTheory/finite-fields/finite-field-existence.md)
- [Polynomials in one variable over a semiring](../../univariate-polynomial-arithmetic/polynomial-ring.md)
- [Multivariate polynomials over a commutative semiring](../../multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/polynomials-with-an-arbitrary-variable-set.md)
- [Total degree of a multivariate polynomial](../../multivariate-polynomials-and-their-coefficients/total-degree-by-exponent-sums.md)
- [Number of ordered factorizations](../../../../Combinatorics/integer-partitions/young-diagrams-statistics/perfect-and-double-perfect-partitions/ordered-factorization-count.md)

## Proof depends on

- [Normalized factors and the degree of a plane polynomial automorphism](normalized-triangular-factors.md), for uniqueness and the product of degrees.
- [Counting the affine terminal factor](affine-automorphisms-of-the-finite-plane.md)
- [Automorphisms with a prescribed ordered list of shear degrees](automorphisms-with-prescribed-shear-degrees.md)
- [Cardinality of a finite tagged union](../../../../SetTheory/finite-sets/cardinality-of-finite-sets/cardinality-of-a-tagged-union.md), with each list of degrees as a tag.
- [Counting finite types by a bijection](../../../../SetTheory/finite-sets/cardinality-of-finite-sets/counting-using-a-bijection.md)

## Related results

- [Negation of Mazur–Orlicz Problem 79 for the plane, as a statement](../mazur-orlicz79-refuted.md), for a triangular example over the real numbers.

## Sources

- Vesselin Drensky and Jie-Tai Yu, [*Automorphisms of polynomial algebras and Dirichlet series*](https://arxiv.org/pdf/0806.0681v2), arXiv:0806.0681v2 (27 June 2008), Introduction, pp. 1–2, for the degree convention and the Jung–van der Kulk structure; Proposition 1.2, pp. 4–6; §2, Theorem 2.1(i) and proof, pp. 6–7. Published in [*Journal of Algebra* **321** (2009), no. 1, 292–302](https://doi.org/10.1016/j.jalgebra.2008.08.026) (not read; unverified).
