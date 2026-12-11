# Three-dimensional Fourier transform of the unit ball

Let $u(x)=\mathbf 1_{\{|x|\le1\}}$ on $\mathbb R^3$, and normalize the Fourier integral by $(2\pi)^{-3}$ in front of the phase $e^{-i\xi\cdot x}$. At nonzero frequency $k=|\xi|$,

$$\widehat u(\xi)=\frac{\sin k-k\cos k}{2\pi^2 k^3}.$$

Here $u$ is the indicator of the solid ball, not the surface measure on its boundary.

## Depends on

- [Measurable scalar indicator function](../../../../MeasureTheory/measurable-spaces/pointwise-bounded-measurable-functions-and-unifo/indicator-const.md)

## Proof depends on

- [Sine integral for a radial spatial Fourier transform](sine-integral-for-a-radial-spatial-fourier-transform.md): for this indicator the remaining radial integral is over $0\le r\le1$ with integrand $r\sin(kr)$.
- [Integral of a derivative on an ordered interval](../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): the derivative of $-r\cos(kr)/k+\sin(kr)/k^2$ is $r\sin(kr)$. Evaluating at one and zero gives the numerator shown.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=201), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §5.2.A, Example 5.2.A.4, (5.2.A.8), p. 190, and its specialization to the ball at the top of p. 191, before Example 5.2.A.5.
