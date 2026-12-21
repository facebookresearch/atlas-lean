# Sine series for ramp forcing with zero endpoint values

Let $u$ be continuous on $[0,1]$ and twice differentiable on $(0,1)$, satisfying

$$
 u''(t)+2u(t)=t\quad(0<t<1),\qquad u(0)=u(1)=0.
$$

Its Fourier sine series is

$$
 u(t)=\sum_{n=1}^\infty \frac{2(-1)^{n+1}}{n\pi\,(2-n^2\pi^2)}\sin(n\pi t),\qquad 0\le t\le1.
$$

The sine coefficient of the forcing $t$ is $2(-1)^{n+1}/(n\pi)$. Applying the differential operator to a sine mode multiplies it by $2-n^2\pi^2$, which is nonzero for every positive integer $n$. The endpoint values above are those of $u$; the forcing's odd extension need not agree at its jump with the one-sided value of the ramp.

## Depends on

- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): the derivatives are interior derivatives; the endpoint values are continuous traces.
- [Symmetric Fourier partial sums](../fourier-partial-sum.md): the odd extension gives a real sine sum when frequencies of opposite signs are paired.
- [Convergence of a series in order](../../../../sequences-and-series/convergence/convergence-tests/riemann-rearrangement-theorem/ordered-has-sum.md)
- [Oriented interval integral](../../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)

## Proof depends on

- [Dirichlet–Jordan theorem on pointwise convergence of Fourier series](../dirichlet-pointwise-convergence.md): the period-two odd reflection of the ramp gives its forcing coefficients in the interior. Apply the same theorem to the odd reflection of the classical solution: this reflection is piecewise smooth and continuous at both joins because $u(0)=u(1)=0$. Thus its sine series recovers $u$ on the closed interval, regardless of the forcing’s jump at the right endpoint.
- [Fundamental theorem of calculus for absolutely continuous functions](../../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md): integration by parts gives $2\int_0^1 t\sin(n\pi t)\,dt=2(-1)^{n+1}/(n\pi)$. For the solution coefficients, test the equation against $s_n(t)=\sin(n\pi t)$ and integrate by parts twice. The endpoint expression $[u's_n-us_n']_0^1$ vanishes since both $s_n$ and $u$ vanish at the ends. Hence $(2-n^2\pi^2)b_n=2(-1)^{n+1}/(n\pi)$.
- [Dirichlet eigenvalues of $-y'' = \lambda y$ on $[0, \pi]$](../../../../ordinary-differential-equations/boundary-value-problems-and-sturm-theory/dirichlet-eigenvalues-eq-nat-sq.md): rescaling to length one gives the Dirichlet eigenvalues $n^2\pi^2$, distinct from the shift $2$.
- [Second derivative of a Dirichlet sine eigenfunction](../../../../ordinary-differential-equations/boundary-value-problems-and-sturm-theory/green-s-operator-of-the-dirichlet-laplacian-on-0/dirichlet-sine-iterated-deriv-two.md): the unit-interval eigenfunction in the linked result differs from $s_n$ by a constant normalization, so the multiplier is the same.

## Sources

- Jiří Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*, edition 6, version 6.12 (December 11, 2026), [§4.4.3, Example 4.4.3, p. 222](https://www.jirka.org/diffyqs/diffyqs.pdf#page=222) (sine coefficients and mode equation), [p. 223](https://www.jirka.org/diffyqs/diffyqs.pdf#page=223) (solution and endpoint values); [§4.4.2, Theorem 4.4.1, p. 220](https://www.jirka.org/diffyqs/diffyqs.pdf#page=220) (reflection and Fourier series). For the nonresonance argument introducing these examples see [§4.1, Theorem 4.1.2 and the following boundary-condition remark, p. 194](https://www.jirka.org/diffyqs/diffyqs.pdf#page=194), as invoked on pp. 221–222. The integration-by-parts check uses the [interval formula with one-sided endpoint derivatives](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/IntervalIntegral/IntegrationByParts.lean#L121-L126).
