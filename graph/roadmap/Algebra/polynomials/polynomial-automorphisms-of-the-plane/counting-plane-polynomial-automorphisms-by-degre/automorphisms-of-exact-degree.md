# Number of plane polynomial automorphisms of exact degree

Let $q$ be a prime power. Count automorphisms of the $\mathbb F_q$-algebra $\mathbb F_q[x,y]$. For $n\ge1$, let $p_n$ count the ordered pairs $(\varphi(x),\varphi(y))$ for which the larger total degree of the two entries is exactly $n$.

In degree one the count is

$$p_1=q^3(q-1)^2(q+1).$$

For $n>1$ it is

$$p_n=\bigl(q(q-1)(q+1)\bigr)^2\sum_{\substack{k\ge1,\ n_1\cdots n_k=n\\ n_1,\ldots,n_k>1}}\left(\frac{q-1}{q}\right)^k q^{n_1+\cdots+n_k}.$$

The sum runs over ordered tuples of integer factors. The entries $\varphi(x)$ and $\varphi(y)$ are polynomials, not their tables of values on $\mathbb F_q^2$.

## Depends on

- [The Galois field with pⁿ elements](../../../../FieldTheory/finite-fields/finite-field-existence.md)
- [Polynomials in one variable over a semiring](../../univariate-polynomial-arithmetic/polynomial-ring.md)
- [Number of ordered factorizations](../../../../Combinatorics/integer-partitions/young-diagrams-statistics/perfect-and-double-perfect-partitions/ordered-factorization-count.md), for the ordered factorizations indexing the sum.

## Proof depends on

- [Normalized factors and the degree of a plane polynomial automorphism](normalized-triangular-factors.md)
- [Order of the general linear group over a finite field](../../../../GroupTheory/linear-groups/card-general-linear-group-finite-field.md), for the number of choices of the invertible linear part in dimension two.

Drensky–Yu count the first affine representative separately from the later ones; a shear of degree $n_i$ has a nonzero leading coefficient and no terms of degree less than two.

## Expansion

Formalize the count for each ordered list of shear degrees and the separate affine count in Drensky–Yu, Theorem 2.1(i) (pp. 6–7).

## Related results

- [Negation of Mazur–Orlicz Problem 79 for the plane, as a statement](../mazur-orlicz79-refuted.md), for a triangular polynomial automorphism over the reals.

## Sources

- Vesselin Drensky and Jie-Tai Yu, [*Automorphisms of polynomial algebras and Dirichlet series*](https://arxiv.org/pdf/0806.0681v2), arXiv:0806.0681v2 (27 June 2008), §2, Theorem 2.1(i) and its proof, pp. 6–7. Published in *Journal of Algebra* 321 (2009), 292–302.
