# Oscillatory Liouville–Green approximation on a finite interval

Let $a<b$ be real. Suppose $q$ is holomorphic and never zero on a complex neighbourhood of $[a,b]$, with $q(x)>0$ on the interval. Take the positive square root there and put

$$
S(x)=\int_a^x\sqrt{q(t)}\,dt.
$$

Assume that $\xi=iS$ extends to a holomorphic coordinate with holomorphic inverse on a neighbourhood of the segment $i[0,S(b)]$, where $i^2=-1$.

In this oscillatory case of Olver and Wong's expansion, for all sufficiently small real $\varepsilon>0$ the equation

$$
\varepsilon^2 y''(x)+q(x)y(x)=0
$$

has complex-valued $C^2$ solutions $y_+$ and $y_-$ on $[a,b]$ with

$$
y_\pm(x)=q(x)^{-1/4}\exp\!\left(\pm\frac{i S(x)}{\varepsilon}\right)
\big(1+R_\pm(x,\varepsilon)\big),\qquad
\sup_{a\le x\le b}|R_\pm(x,\varepsilon)|=O(\varepsilon)
$$

as $\varepsilon\downarrow0$. The positive fourth root fixes the amplitude convention.

## Depends on

- [Oriented interval integral](../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md): the phase $S$.
- [Holomorphic function](../../complex-analysis/cauchy-theory/cauchy-riemann-equations/holomorphic-function.md)
- [Continuous differentiability on a set](../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Big O](../big-o-along-a-filter/eventual-domination-by-one-constant.md)

## Proof depends on

- [Chain rule in one variable](../../calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md)
- [Product rule](../../calculus-in-normed-spaces/frechet-derivatives/derivative-of-a-product-in-a-normed-algebra.md)
- [Existence and uniqueness for linear systems](../../ordinary-differential-equations/linear-systems-and-fundamental-matrices/exists-unique-has-deriv-at-eq-continuous.md): extend the coefficients constantly past the endpoints.
- [Variation of constants on a compact interval](../../ordinary-differential-equations/variation-of-constants-on-a-compact-interval.md): the transformed oscillator with the remainder as forcing.
- [Modulus of the complex exponential](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/modulus-of-the-complex-exponential.md): the oscillatory factor has modulus one.
- [Integral Gronwall inequality](../../ordinary-differential-equations/existence-and-uniqueness-of-solutions/gronwall-inequality/gronwall-inequality-integral-form.md)

## Sources

- F. W. J. Olver and R. Wong, [*NIST Digital Library of Mathematical Functions*, §2.8](https://dlmf.nist.gov/2.8#ii), version 1.2.9 (15 December 2026), (2.8.1)–(2.8.5) and (2.8.10)–(2.8.13) with the path and variation conditions following (2.8.13). This is the first term ($n=1$), with $u=1/\varepsilon$, $f=-q$, $g=0$ and both reference points at $\xi=0$. The paths are vertical, so their real parts are constant. A constant phase from the fourth root of $-q$ is absorbed into each solution.
