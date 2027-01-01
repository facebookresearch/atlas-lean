# For every $a>0$, $\mathrm{Ai}(s)=\frac1{2\pi}\int_{\mathbb R}e^{i((v+ia)^3/3+s(v+ia))}\,dv$, an absolutely convergent integral independent of $a$

Let $\mathrm{Ai}$ be the real solution of $y''(s)=s\,y(s)$ on $\mathbb R$ with $\mathrm{Ai}(0)=3^{-2/3}/\Gamma(2/3)$ and $\mathrm{Ai}'(0)=-3^{-1/3}/\Gamma(1/3)$. For real $s$ and $a>0$ the shifted contour integral

$$A_a(s)=\frac1{2\pi}\int_{\mathbb R}e^{i((v+ia)^3/3+s(v+ia))}\,dv$$

converges absolutely and does not depend on $a$; these facts, and the Airy equation for $A_a$, are known for contour-defined Airy functions. This page identifies the contour integral with the normalization above: $A_a(s)=\mathrm{Ai}(s)$ for every $a>0$ and every real $s$.

## Depends on

- [Real-axis estimates for the Airy functions](../../asymptotic-analysis/oscillator-averaging-and-turning-points/airy-real-axis-estimates.md): the normalization of $\mathrm{Ai}$ by its data at $0$.
- [Airy’s ordinary differential equation](airy-equation.md)

## Proof depends on

- [Cauchy–Goursat theorem for rectangles](../../complex-analysis/cauchy-theory/contour-integrals-over-rectangles/boundary-integral-eq-zero.md): zero boundary integral on rectangles.
- [Cauchy's theorem for cycles](../../complex-analysis/cauchy-theory/the-general-cauchy-theorem-and-integral-formula/sum-curve-integral-eq-zero.md): integral zero for an entire integrand over a closed cycle.
- [Parameter derivative of an integral under a dominated derivative](../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md): differentiating $A_a$ in $s$.
- [Evaluating a generalised exponential moment](../gamma-function/a-gamma-integral-with-a-power-in-the-exponential/evaluating-a-generalised-exponential-moment.md): the moment formula before scaling.
- [Euler's reflection formula for the complex Gamma function](../gamma-function/gamma-reflection-formula.md): the reflection identity.
- [Global existence and uniqueness for homogeneous linear ODEs](../../ordinary-differential-equations/linear-systems-and-fundamental-matrices/exists-unique-has-deriv-at-eq-continuous.md): uniqueness of the solution of the first-order system for $(y,y')$ with given data at $0$.
- $\sin\phi\ge2\phi/\pi$ for $0\le\phi\le\pi/2$ (plain text).

## Related topics

- [Airy](../../../Probability/stochastic-processes/stochastic-heat-equation-and-kpz/airy.md): the Airy contour integral along rays.
- [The cubic Fourier phase of a tempered Airy solution](the-cubic-fourier-phase-of-a-tempered-airy-solution.md)

## Expansion

- Formalize the identification of the shifted contour integral with the gamma-normalized Airy function.

## Sources

- The result is derived here.
