# Gaussian primitive for a step on the line

For diffusivity $k>0$ and $t>0$ let $G(x,t)=(4\pi kt)^{-1/2}\exp(-x^2/(4kt))$. The spatial primitive starting at the left end of the real line is

$$U(x,t)=\int_{-\infty}^x G(y,t)\,dy=\frac1{\sqrt\pi}\int_{-\infty}^{x/\sqrt{4kt}}e^{-s^2}\,ds.$$

It satisfies $U_t=kU_{xx}$. As $t\downarrow0$, $U(x,t)$ tends to $0$ for $x<0$ and to $1$ for $x>0$. These are the pointwise initial data away from the discontinuity, not a continuous initial trace on the whole line.

## Depends on

- [Gaussian solution of the diffusion equation on the line](../../fick-diffusion/gauss.md)
- [Bochner integral](../../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [The Gaussian solves the diffusion equation](../../fick-diffusion/gauss-pde.md): write $U_x=G$. Ivrii differentiates the heat residual in $x$ to see that $U_t-kU_{xx}$ is spatially constant, then uses decay at the left end to set the constant to zero.
- [Parameter derivative of an integral under a dominated derivative](../../../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md): at positive times in a compact interval contained in $(0,\infty)$, the time derivative of the Gaussian is dominated in space by a constant times $(1+y^2)e^{-c y^2}$ for some $c>0$. This justifies the time derivative under the integral and gives $U_t(x,t)\to0$ as $x\to-\infty$.
- [Gauss xderiv value](../../fick-diffusion/gauss-xderiv-value.md): $U_{xx}=G_x$ also vanishes on the far left by the explicit Gaussian derivative.
- [The Gaussian conserves total mass](../../fick-diffusion/gauss-mass.md): use mass one when the upper limit in the rescaled integral tends to positive infinity.
- [Tail integral form of the complementary error function](../../fick-diffusion/erfc-tail.md): for a negative upper limit, reflect the even Gaussian and integrate its right tail; for a positive upper limit, subtract the right tail from the total integral.
- [The complementary error function vanishes at infinity](../../fick-diffusion/erfc-tendsto-at-top.md): both tail errors tend to zero as the absolute value of the rescaled endpoint tends to infinity.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=112), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §3.1, (3.1.9)–(3.1.10) on p. 101 and Proposition 3.1.2 with (3.1.11)–(3.1.12), p. 102. The primitive in (3.1.11) uses a dummy spatial variable distinct from the upper endpoint.
