# Unit improper mass for a self-similar solution of the free Schrödinger equation

Let $k>0$ and $t>0$. A self-similar solution of $u_t=ik\,u_{xx}$ on the real line with spatial integral one is

$$
 u(x,t)=t^{-1/2}F(x/\sqrt t),\qquad F(\xi)=\frac{e^{-i\pi/4}}{\sqrt{4\pi k}}\exp\!\left(\frac{i\xi^2}{4k}\right).
$$

Here integral one means $\lim_{A,B\to+\infty}\int_{-A}^B u(x,t)\,dx=1$ with $A$ and $B$ independent. The modulus is constant in $x$, so the integral is **not** an absolutely convergent Lebesgue integral. Gaussian damping gives the same normalization: $\lim_{\varepsilon\downarrow0}\int_{\mathbb R} e^{-\varepsilon x^2}u(x,t)\,dx=1$.

## Depends on

- [Free Schrödinger propagator and dispersive $L^1$ to $L^\infty$ decay](../../harmonic-analysis/dispersive-equations-and-bourgain-spaces/free-schrodinger-propagator-dispersive-decay.md)
- [Oriented interval integral](../../../MeasureTheory/integration/oriented-interval-integral.md)
- [Bochner integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Chain rule for derivatives of functions of one variable over normed fields](../../calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md)
- [Integral of a derivative on an ordered interval](../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)
- [Fourier transform of a Gaussian on a real inner product space](../../harmonic-analysis/time-frequency-representations/gaussian-fourier-transform.md)

## Expansion

A good expansion links:

- Improper integral over $\mathbb R$ with independent endpoints $\lim_{A,B\to+\infty}\int_{-A}^B$, and the Cauchy criterion for its existence.
- Uniform tail bound: $\bigl|\int_\alpha^\beta e^{-(\varepsilon-ia)x^2}\,dx\bigr|\le1/(a\alpha)$ for $0<\alpha<\beta$, $a>0$ and every $\varepsilon\ge0$.
- Gaussian integral with a complex parameter: $\int_{\mathbb R}e^{-bx^2}\,dx=\sqrt\pi/\sqrt b$ for $\operatorname{Re}b>0$, with the principal square root.
- Continuity of the principal square root on $\mathbb C\setminus(-\infty,0]$.
- Fresnel integral: $\lim_{A,B\to+\infty}\int_{-A}^Be^{iax^2}\,dx=\sqrt{\pi/a}\,e^{i\pi/4}$ for $a>0$, equal to the limit of the Gaussian-damped integrals.
- [Gaussian integral](../../real-functions/integration/elementary-derivatives-and-integrals/integrable-and-integral-gaussian.md)

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=135), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Problems to Chapter 3, Problem 12, printed p. 125, for the setting: a self-similar solution of $u_t=ik\,u_{xx}$ with spatial integral one. The reading of that integral as two independent improper limits is made here. The main result is derived here.
