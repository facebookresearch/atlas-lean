# Distance to a finite span of powers in $L^2[0,1]$

Let $n\ge1$ be an integer, let $\alpha_1,\ldots,\alpha_n$ be distinct real numbers greater than $-1/2$, and let $m$ be a nonnegative integer different from all the $\alpha_j$. With Lebesgue measure on $[0,1]$,

$$
\min_{c_1,\ldots,c_n\in\mathbb C}
\left\|x^m-\sum_{j=1}^n c_j x^{\alpha_j}\right\|_{L^2[0,1]}
=\frac{1}{\sqrt{2m+1}}\prod_{j=1}^n\frac{|m-\alpha_j|}{m+\alpha_j+1}.
$$

The powers are real on $0<x\le1$, viewed as complex functions. Their values at zero do not affect the norm.

## Depends on

- [Real power of a real number](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow.md): real exponents on the positive half-line.
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): the norm with $p=2$ and complex scalars.
- [Lebesgue measure on the real line](../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md): restrict the measure to $[0,1]$.
- [Span of a set of vectors](../../../LinearAlgebra/bases-and-dimension/span.md): the finite linear combinations over $\mathbb C$.

## Proof depends on

- [Derivatives and integrals of power laws](../../real-functions/integration/elementary-derivatives-and-integrals/has-deriv-at-and-integral-power-law.md): entries of the matrix of pairwise inner products of the powers.
- [Closed subspaces as ranges of orthogonal projections](../../hilbert-spaces/hilbert-projection-theorem/closed-subspaces-and-ranges-of-orthogonal-projections.md): orthogonality to the finite span.
- [Distance to a subspace as the norm of the projection residual](../../hilbert-spaces/derivatives-of-the-norm/inf-dist-eq-norm-sub-star-projection.md): the error attained by the orthogonal projection.
- [A polynomial over an integral domain has at most as many roots as its degree](../../../Algebra/zeros-of-polynomials/card-roots-le-degree.md): the degree bound for the numerator of the residual moment function.

## Sources

- P. Borwein and T. Erdélyi, [*The full Müntz theorem in $C[0,1]$ and $L_1[0,1]$*](https://people.tamu.edu/~terdelyi/papers-online/Fullmuntz.pdf), Journal of the London Mathematical Society (2) 54 (1996), 102–110, author version, §4, p. 6, first display in the proof of Theorem 2.2, immediately before (4.1); see §2, p. 3, for the exponent range.
