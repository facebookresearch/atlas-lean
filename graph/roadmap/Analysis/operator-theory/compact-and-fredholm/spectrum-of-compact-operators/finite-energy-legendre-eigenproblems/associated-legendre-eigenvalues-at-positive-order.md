# Associated Legendre eigenvalues at positive order

Fix an integer $m\ge1$, set $J=(-1,1)$ and $p(x)=1-x^2$, and use Lebesgue measure $dx$. For this order the energy space consists of $L^2(J,dx)$ classes with a locally absolutely continuous representative satisfying the integral condition below. Consider the eigenproblem

$$
-(pu')'+\frac{m^2}{p}u=\lambda u\quad(-1<x<1),\qquad
\int_{-1}^{1}\left(p(x)|u'(x)|^2+\frac{|u(x)|^2}{p(x)}\right)dx<\infty,
$$

the eigenvalues are $n(n+1)$ for the integers $n=m,m+1,\ldots$. The corresponding eigenfunctions are the associated Legendre functions $P_n^m$. Here an eigenfunction is a nonzero member of the indicated space with a $C^2(J)$ representative solving the differential equation on $J$.

## Depends on

- [Associated Legendre functions on the interval](associated-legendre-functions-on-the-interval.md)
- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Absolutely continuous function on an interval](../../../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md): on each compact subinterval of $J$, not up to the singular endpoints.
- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): order two on the open interval for a classical eigensolution.
- [Lebesgue measure on the real line](../../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md): restricted to $J$.
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Lower Lebesgue integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral.md)
- [Eigenspace of a linear map](../../../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenspace.md)

## Expansion

Attach the positive-order Legendre differential identity and the finite-energy selection of the allowable degrees stated in Example 10.32, p. 272.

## Sources

- John K. Hunter and Bruno Nachtergaele, [*Applied Analysis*, Chapter 10](https://www.math.ucdavis.edu/~hunter/book/ch10.pdf#page=29), World Scientific, §10.5, Example 10.32, p. 272, positive-order problem, eigenvalues and associated Legendre eigenfunctions after (10.39).
