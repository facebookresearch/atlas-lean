# Associated Legendre eigenvalues at positive order

Fix an integer $m\ge1$ and put $p(x)=1-x^2$ on $(-1,1)$. For a scalar $\lambda\in\mathbb C$ and a nonzero $u\in C^2((-1,1);\mathbb C)$, impose the differential equation and finite-energy condition

$$
-(pu')'+\frac{m^2}{p}u=\lambda u\quad(-1<x<1),\qquad
\int_{-1}^{1}\left(p(x)|u'(x)|^2+\frac{|u(x)|^2}{p(x)}\right)dx<\infty,
$$

the eigenvalues are $n(n+1)$ for $n=m,m+1,\ldots$, with corresponding eigenfunctions $P_n^m$.

## Depends on

- [Associated Legendre functions on the interval](associated-legendre-functions-on-the-interval.md)
- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): order two on the open interval for a classical eigensolution.
- [Lebesgue measure on the real line](../../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md): restricted to $(-1,1)$.
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Lower Lebesgue integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral.md)
- [Eigenspace of a linear map](../../../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenspace.md)

## Proof depends on

- [Differential equation for associated Legendre functions of positive order](positive-order-legendre-differential-equation.md)
- [Finite energy of the positive-order Legendre modes](finite-energy-of-positive-order-legendre-modes.md)

## Expansion

Attach the converse: if a nonzero solution has finite energy, then $\lambda=n(n+1)$ for some integer $n\ge m$. For $\lambda=\nu(\nu+1)$ with $\nu\in\mathbb C$, show why finite energy forces the solution that decays at each endpoint, up to a scalar. Link the criterion for the two endpoint solutions to be linearly dependent (DLMF §14.2(iii)).

## Sources

- John K. Hunter and Bruno Nachtergaele, [*Applied Analysis*, Chapter 10](https://www.math.ucdavis.edu/~hunter/book/ch10.pdf#page=29), World Scientific, §10.5, Example 10.32, p. 272, positive-order problem, eigenvalues and associated Legendre eigenfunctions after (10.39).
- NIST, *Digital Library of Mathematical Functions*, release 1.2.9 (15 December 2026), [§14.2(iii)](https://dlmf.nist.gov/14.2.iii), the dependence criterion for the Ferrers solutions $\mathsf{P}_\nu^{-m}(x)$ and $\mathsf{P}_\nu^{-m}(-x)$, not a finite-energy criterion.
