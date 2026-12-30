# Nonzero discriminant and separability of a monic polynomial

Let $f\in F[X]$ be monic of degree $n\ge1$ over a field $F$. List its roots $\alpha_1,\ldots,\alpha_n$ with multiplicity in an extension field in which $f$ splits. Write

$$
D(f)=\prod_{1\le i<j\le n}(\alpha_i-\alpha_j)^2
$$

for its discriminant, with the empty product equal to $1$ when $n=1$. The following conditions are equivalent:

- $D(f)\ne0$.
- The entries of the root list are pairwise distinct.
- $f$ is separable over $F$.

## Depends on

- [Field](../../../rings-and-fields/field.md)
- [Monic polynomials of fixed degree](../../univariate-polynomial-arithmetic/monic-polynomials-of-fixed-degree/statement.md)
- [Every polynomial over a field has a splitting field](../../../../FieldTheory/extensions-and-closure/normal-extensions-and-splitting-fields/splitting-field-existence.md)
- [The discriminant as a symmetric function of the roots](../../multivariate-polynomials-and-their-coefficients/symmetric-polynomials/discriminant.md)
- [Coprimality of a polynomial with its derivative](../../../../FieldTheory/extensions-and-closure/separable-and-purely-inseparable-extensions/separable-polynomials-over-a-commutative-semirin/coprimality-of-a-polynomial-with-its-derivative.md), for the definition of separability.

## Proof depends on

- [Coprimality test for polynomial separability](../../../../FieldTheory/extensions-and-closure/separable-and-purely-inseparable-extensions/separable-contraction-of-irreducible-polynomials/separability-and-the-formal-derivative.md), for the criterion in terms of root multiplicities.
- [Field](../../../rings-and-fields/field.md), for the absence of zero divisors in the extension field.

## Sources

- Richard G. Swan, [*Factorization of polynomials over finite fields*](https://msp.org/pjm/1962/12-3/pjm-v12-n3-p27-s.pdf), *Pacific Journal of Mathematics* 12 (1962), no. 3, 1099–1106, §1, p. 1099, for the discriminant and the repeated-root test over a field.
- Biswajit Koley and A. Satyanarayana Reddy, [*Survey on irreducibility of trinomials*](https://arxiv.org/pdf/2012.07568v1), arXiv:2012.07568v1 (2020), §4, p. 19, for the criterion over $\mathbb Q$ for polynomials with integer coefficients.
- Pinned Mathlib: [Polynomial.nodup_aroots_iff_of_splits](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/Separable.lean#L460-L462 "Polynomial.nodup_aroots_iff_of_splits"), for separability in terms of roots in any extension in which the polynomial splits, and [Finset.prod_ne_zero_iff](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/BigOperators/GroupWithZero/Finset.lean#L63-L65 "Finset.prod_ne_zero_iff"), for nonvanishing of a finite product.
