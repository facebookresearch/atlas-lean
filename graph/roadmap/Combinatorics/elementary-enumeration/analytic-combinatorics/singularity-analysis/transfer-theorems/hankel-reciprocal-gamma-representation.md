# Hankel integral for the reciprocal gamma function

Let $\mathcal H=\mathcal H_1$ be the [unit Hankel contour](hankel-scaled-contour-integral.md): traverse the upper horizontal ray from the right to $i$, follow the left unit semicircle counterclockwise to $-i$, then traverse the lower horizontal ray to the right. Let $\Gamma$ be the complex Gamma function and extend its reciprocal by zero at $s=0,-1,-2,\ldots$. For every $s\in\mathbb C$,

$$\frac{1}{\Gamma(s)}=-\frac{1}{2\pi i}\int_{\mathcal H} e^{-t}\exp\bigl(-s\operatorname{Log}(-t)\bigr)\,dt.$$

Here $\operatorname{Log}$ is the principal logarithm, so $\operatorname{Log}(-t)=0$ at $t=-1$; the two horizontal ray integrals are improper. Reversing the path changes the prefactor to $1/(2\pi i)$ for the same reciprocal Gamma value.

## Depends on

- [The scaled Hankel contour and its integrand](hankel-scaled-contour-integral.md), with scale $1$.
- [The complex Gamma function](../../../../../Analysis/special-functions/gamma-function/gamma-function-no-zeros.md).

## Proof depends on

- [The two Euler ray limits](hankel-euler-ray-limits.md), to compute the scale-invariant contour integral for real $s<0$ by shrinking the scale to zero.
- [Euler's reflection formula](../../../../../Analysis/special-functions/gamma-function/gamma-reflection-formula.md), to identify the computed value at negative real nonintegers.
- [Entire dependence of the Hankel integral on the exponent](hankel-integral-entire-in-exponent.md) and [entireness of the reciprocal Gamma function](../../../../../Analysis/special-functions/gamma-function/reciprocal-gamma-entire.md).
- [Identity theorem for holomorphic maps](../../../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/identity-and-open-mapping-theorems-for-holomorph/eq-of-frequently-eq.md), to extend the equality from negative real nonintegers to all of $\mathbb C$.

## Sources

- Philippe Flajolet and Robert Sedgewick, [*Analytic Combinatorics*](https://ac.cs.princeton.edu/home/AC.pdf), 1st ed., Cambridge University Press, 2009, §B.3, Theorem B.1, Eqs. (13)–(14) and Note B.8, p. 745; the text before Eq. (15), p. 746, for the entire reciprocal Gamma function, and Eq. (17) on the same page for the reflection formula. Section VI.2, Eqs. (16)–(18), p. 382, use the reversed orientation for coefficient extraction.
