# Frobenius solutions on the positive side of a singular point

Consider $P(x)y''+Q(x)y'+R(x)y=0$ with real polynomial coefficients and $P$ not identically zero. In Lebl’s polynomial convention, zero is a regular singular point when $P(0)=0$ and the limits of $xQ(x)/P(x)$ and $x^2R(x)/P(x)$ as $x\to0$ are finite.

A nonzero Frobenius solution with leading exponent $r$ on the positive side of zero is a solution on some $0<x<\varepsilon$ of the form

$$y(x)=x^r\sum_{k=0}^{\infty}a_k x^k,\qquad a_0\ne0,$$

where the power series converges near zero. For complex $r$, use $x^r=\exp(r\log x)$ with the real logarithm. At a regular singular point, substitute the series and collect terms in ascending integer shifts of $r$. Setting the coefficient at the first such shift to zero, before choosing $r$, gives the indicial equation; its roots are the indicial roots.

## Depends on

- [Polynomials in one variable over a semiring](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md): here the coefficient ring is real.
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): derivatives are in the real variable $x$.
- [Real logarithm](../../../special-functions/elementary-transcendental-functions/real-logarithm/log.md)
- [Exp Solution](../../../ordinary-differential-equations/stability-of-linear-systems/instability-of-linear-delay-equations/exp-solution.md): with real time $t=\log x$, exponent $r$ and scalar amplitude one, this exponential path gives the positive-side power.
- [Convergence of a series in order](../../convergence/riemann-rearrangement-theorem/ordered-has-sum.md): take partial sums in increasing $k$, componentwise for complex coefficients.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), sixth edition, version 6.11, §7.3.1, pp. 342–343 (positive side and nonzero leading coefficient), and §7.3.2, pp. 345–347, definition of a regular singular point, equation (7.3), the terminology following Theorem 7.3.1, and items (i), (ii), (vi).
