# Automorphisms with a prescribed ordered list of shear degrees

Let $q$ be a prime power. Write each $\mathbb F_q$-algebra automorphism of $\mathbb F_q[x,y]$ in the normalized form

$$
\alpha_1\circ\beta_1\circ\cdots\circ\alpha_k\circ\beta_k\circ\lambda,
$$

where composition acts on polynomials, $\beta_i=(x+h_i(y),y)$ with $0\ne h_i\in y^2\mathbb F_q[y]$, and $\lambda$ is affine. Each $\alpha_i$ has the form $(y,x+a_i y)$ with $a_i\in\mathbb F_q$, except that $\alpha_1$ may instead be the identity.

For a fixed ordered list of integers $n_1,\ldots,n_k$ with $k\ge1$ and each $n_i\ge2$, the number of such automorphisms with $\deg h_i=n_i$ for all $i$ is

$$
(q+1)q^{k-1}\left(\prod_{i=1}^k (q-1)q^{n_i-2}\right)q^3(q-1)^2(q+1).
$$

## Depends on

- [The Galois field with pⁿ elements](../../../../FieldTheory/finite-fields/finite-field-existence.md)
- [Multivariate polynomials over a commutative semiring](../../multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/polynomials-with-an-arbitrary-variable-set.md)
- [Polynomials in one variable over a semiring](../../univariate-polynomial-arithmetic/polynomial-ring.md)
- [Normalized factors and the degree of a plane polynomial automorphism](normalized-triangular-factors.md)

## Proof depends on

- [Choices of the initial and later affine representatives](choices-of-affine-representatives.md)
- [Counting normalized shears of prescribed degree](normalized-shears-of-prescribed-degree.md)
- [Counting the affine terminal factor](affine-automorphisms-of-the-finite-plane.md)
- [Counting finite dependent tuples](../../../../SetTheory/finite-sets/cardinality-of-finite-sets/counting-dependent-tuples.md)
- [Counting a finite Cartesian product](../../../../SetTheory/finite-sets/cardinality-of-finite-sets/counting-a-finite-cartesian-product/counting-a-finite-cartesian-product.md)
- [Counting finite types by a bijection](../../../../SetTheory/finite-sets/cardinality-of-finite-sets/counting-using-a-bijection.md)

## Sources

- Vesselin Drensky and Jie-Tai Yu, [*Automorphisms of polynomial algebras and Dirichlet series*](https://arxiv.org/pdf/0806.0681v2), arXiv:0806.0681v2 (27 June 2008), §1, composition convention and Proposition 1.2, pp. 4–6; §2, proof of Theorem 2.1(i), pp. 6–7, the summand for a fixed factorization. Published in [*Journal of Algebra* **321** (2009), no. 1, 292–302](https://doi.org/10.1016/j.jalgebra.2008.08.026) (not read; unverified).
