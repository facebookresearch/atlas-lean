# Number of plane coordinate polynomials of exact degree

For a prime power $q$, a coordinate polynomial in $\mathbb F_q[x,y]$ is a polynomial $f$ that occurs as $\varphi(x)$ for some $\mathbb F_q$-algebra automorphism $\varphi$. Let $l_n$ be the number of **distinct polynomials** $f$ of total degree exactly $n$ with this property. Write $p_n$ for the number of automorphisms whose two generator images have maximum total degree $n$.

The linear coordinates, including their constant terms, give

$$l_1=(q-1)q(q+1).$$

For $n>1$ the count is

$$l_n=\frac{p_n}{(q-1)q(q+1)}=q(q-1)(q+1)\sum_{\substack{k\ge1,\ n_1\cdots n_k=n\\ n_1,\ldots,n_k>1}}\left(\frac{q-1}{q}\right)^k q^{n_1+\cdots+n_k}.$$

Here the indexing tuples are ordered, and each factor is an integer greater than one. Different choices of a second generator do not give new coordinates when the first polynomial stays the same.

## Depends on

- [The Galois field with pⁿ elements](../../../../FieldTheory/finite-fields/finite-field-existence.md)
- [Polynomials in one variable over a semiring](../../univariate-polynomial-arithmetic/polynomial-ring.md)
- [Number of ordered factorizations](../../../../Combinatorics/integer-partitions/young-diagrams-statistics/perfect-and-double-perfect-partitions/ordered-factorization-count.md), for the integer tuples in the formula.

## Proof depends on

- [Number of plane polynomial automorphisms of exact degree](plane-automorphism-count-by-ordered-factorizations.md), for the count of automorphisms of exact degree.
- [Normalized factors and the degree of a plane polynomial automorphism](normalized-triangular-factors.md)

For $\deg f=n>1$, Drensky–Yu count pairs $(f,g)$ with $\deg g<n$. Their proof uses the Jung–van der Kulk description: once one such companion $g$ is fixed, the other lower-degree companions are $cg+d$ with $c\ne0$ and $c,d\in\mathbb F_q$.

## Expansion

Formalize the count via lower-degree companions and the separate linear case in Drensky–Yu, Theorem 2.2(i) (pp. 8–9).

## Related results

- [Negation of Mazur–Orlicz Problem 79 for the plane, as a statement](../mazur-orlicz79-refuted.md), for a triangular polynomial automorphism over the reals.

## Sources

- Vesselin Drensky and Jie-Tai Yu, [*Automorphisms of polynomial algebras and Dirichlet series*](https://arxiv.org/pdf/0806.0681v2), arXiv:0806.0681v2 (27 June 2008), §2, Theorem 2.2(i) and its proof, pp. 8–9, including the lower-degree companion description attributed there to Jung–van der Kulk. Published in [*Journal of Algebra* **321** (2009), no. 1, 292–302](https://doi.org/10.1016/j.jalgebra.2008.08.026) (not read; unverified).
