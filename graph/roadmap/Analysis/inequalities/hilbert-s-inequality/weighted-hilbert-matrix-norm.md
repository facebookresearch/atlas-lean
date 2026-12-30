# Operator norm of the Hilbert matrix with local gap weights

Let $I$ be a finite set with at least two elements, and let $(\lambda_r)_{r\in I}$ be pairwise distinct
real numbers. For each $r$ put $d_r=\min_{s\in I,\,s\ne r}|\lambda_r-\lambda_s|$. Define the real matrix $B$ by

$$
B_{rs}=\begin{cases}
0 & r=s,\\[2pt]
\dfrac{\sqrt{d_r d_s}}{\lambda_r-\lambda_s} & r\ne s.
\end{cases}
$$

Its operator norm on $\mathbb C^I$ with the Euclidean norm satisfies

$$
\|B\|_{2\to 2}\le \frac{3\pi}{2}.
$$

## Depends on

- [Finite set](../../../SetTheory/finite-sets/finite-set.md)
- [Real square root](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)
- [The operator norm as the infimum of uniform bounds](../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/operator-norm-of-a-bounded-linear-map/the-operator-norm-as-the-infimum-of-uniform-boun.md)

## Proof depends on

- [When the circle norm equals the absolute value](circle-norm-eq-abs.md)
- [Montgomery–Vaughan weighted Hilbert inequality for the cosecant kernel](../../../NumberTheory/distribution-of-primes/sieve-methods/large-sieve/weighted-hilbert-cosecant.md)
- [Limit of the sine quotient at zero](sine-quotient-limit-at-zero.md)
- [A matrix criterion for a symmetric operator](../../../LinearAlgebra/eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/hermitian-matrices-in-orthonormal-coordinates/a-matrix-criterion-for-a-symmetric-operator.md)
- [Bounding the numerical radius from above](../../operator-theory/spectral-theory/numerical-range-and-numerical-radius/numerical-radius-le.md)
- [Numerical radius of a self-adjoint operator](../../operator-theory/spectral-theory/numerical-range-and-numerical-radius/numerical-radius-eq-norm-of-is-self-adjo.md)

## Sources

- Emmanuel Preissmann and Olivier Lévêque, [*On generalized weighted Hilbert matrices*](https://arxiv.org/abs/1303.1085v1),
  Pacific Journal of Mathematics 265 (2013), 199–219. In arXiv:1303.1085v1, see p. 1 (norm convention),
  §2.3, (7) and §2.4, (8) on pp. 4–5 for the matrix and the Montgomery–Vaughan bound.
