# Sine series for ramp forcing with zero endpoint values

On the unit interval let $u$ solve

$$
 u''(t)+2u(t)=t\quad(0<t<1),\qquad u(0)=u(1)=0.
$$

Its Fourier sine series is

$$
 u(t)=\sum_{n=1}^\infty \frac{2(-1)^{n+1}}{n\pi\,(2-n^2\pi^2)}\sin(n\pi t),\qquad 0\le t\le1.
$$

The sine coefficient of the forcing $t$ is $2(-1)^{n+1}/(n\pi)$. Applying the differential operator to a sine mode multiplies it by $2-n^2\pi^2$, which is nonzero for every positive integer $n$. The endpoint values above are those of $u$; the forcing's odd extension need not agree at its jump with the one-sided value of the ramp.

## Depends on

- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): the primes denote ordinary derivatives in the interval variable.
- [Symmetric Fourier partial sums](../fourier-partial-sum.md): the odd extension gives a real sine sum when frequencies of opposite signs are paired.
- [Convergence of a series in order](../../../../sequences-and-series/convergence/riemann-rearrangement-theorem/ordered-has-sum.md)
- [Oriented interval integral](../../../../../MeasureTheory/integration/oriented-interval-integral.md)

## Proof depends on

- [Dirichlet–Jordan theorem on pointwise convergence of Fourier series](../dirichlet-pointwise-convergence.md): the odd period-two extension gives the sine expansion of the ramp in the open interval after rescaling the angle.
- [Fundamental theorem of calculus for absolutely continuous functions](../../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md): evaluating $2\int_0^1 t\sin(n\pi t)\,dt$ gives the forcing coefficient.
- [Dirichlet eigenvalues of $-y'' = \lambda y$ on $[0, \pi]$](../../../../ordinary-differential-equations/dirichlet-eigenvalues-eq-nat-sq.md): rescaling to length one gives the Dirichlet eigenvalues $n^2\pi^2$, distinct from the shift $2$.

## Sources

- Jiří Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*, edition 6, version 6.12 (December 11, 2026), [§4.4.3, Example 4.4.3, p. 222](https://www.jirka.org/diffyqs/diffyqs.pdf#page=222) (sine coefficients and mode equation), [p. 223](https://www.jirka.org/diffyqs/diffyqs.pdf#page=223) (solution and endpoint values); [§4.4.2, Theorem 4.4.1, p. 220](https://www.jirka.org/diffyqs/diffyqs.pdf#page=220) (reflection and Fourier series).
