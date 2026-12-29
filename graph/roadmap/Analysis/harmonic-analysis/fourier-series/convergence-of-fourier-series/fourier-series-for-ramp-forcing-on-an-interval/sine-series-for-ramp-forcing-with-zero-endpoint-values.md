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

## Sources

- Jiří Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*, edition 6, version 6.12 (December 11, 2026), [§4.4.3, Example 4.4.3, p. 222](https://www.jirka.org/diffyqs/diffyqs.pdf#page=222) (sine coefficients and mode equation), [p. 223](https://www.jirka.org/diffyqs/diffyqs.pdf#page=223) (solution and endpoint values); [§4.4.2, Theorem 4.4.1, p. 220](https://www.jirka.org/diffyqs/diffyqs.pdf#page=220) (reflection and Fourier series). For the nonresonance argument introducing these examples see [§4.1, Theorem 4.1.2 and the following boundary-condition remark, p. 194](https://www.jirka.org/diffyqs/diffyqs.pdf#page=194), as invoked on pp. 221–222. The integration-by-parts check uses the [interval formula with one-sided endpoint derivatives](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/IntervalIntegral/IntegrationByParts.lean#L121-L126).
