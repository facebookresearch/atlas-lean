# Heat evolution of a triangular initial profile

Take the heat equation $u_t=4u_{xx}$ on the whole real line, with continuous initial temperature $g(x)=\max(1-|x|,0)$. For $t>0$ put $s=4\sqrt t$, $z_+=(x+1)/s$, $z_0=x/s$, and $z_-=(x-1)/s$. With $\operatorname{erf}(z)=2\pi^{-1/2}\int_0^z e^{-w^2}\,dw$, a bounded solution with this initial trace is

$$
\begin{aligned}
u(x,t)={}&\tfrac{1+x}{2}\bigl(\operatorname{erf}(z_+)-\operatorname{erf}(z_0)\bigr)
+\tfrac{1-x}{2}\bigl(\operatorname{erf}(z_0)-\operatorname{erf}(z_-)\bigr)\\
&+\frac{s}{2\sqrt\pi}\bigl(e^{-z_+^2}+e^{-z_-^2}-2e^{-z_0^2}\bigr).
\end{aligned}
$$

The formula is for positive time; at $t=0$ the data are imposed by $u(x,t)\to g(x)$ for each fixed $x$, including the corners of the profile.

## Depends on

- [Gaussian solution of the diffusion equation on the line](../fick-diffusion/gauss.md): use the mass-one kernel with diffusivity four, $(s\sqrt\pi)^{-1}e^{-(x-y)^2/s^2}$.
- [Complementary error function](../fick-diffusion/erfc.md): in the linked normalization $\operatorname{erf}=1-\operatorname{erfc}$.

## Proof depends on

- [The heat solution at positive times](heat-solution-of-pos.md): split the Gaussian convolution at the corner $y=0$. The surviving intervals are $[-1,0]$, where $g(y)=1+y$, and $[0,1]$, where $g(y)=1-y$.
- [Integral of a derivative on an ordered interval](../../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): after the substitution $w=(y-x)/s$, integrate the constant parts using the error function and the linear parts using $(e^{-w^2})'=-2we^{-w^2}$. Both intervals have an endpoint at $y=0$, producing the two negative copies of $e^{-z_0^2}$.
- [Time derivative of the time-scaled heat solution](heat-solution-has-deriv-at-time-scaled.md): the tent is bounded and continuous. For the standard heat convolution evaluated at time $4t$, the time derivative is four times its second spatial derivative.
- [Initial trace of the time-scaled heat solution](heat-solution-tendsto-zero-scaled.md): the same continuous-data trace applies even where $g$ lacks a derivative. The value at time zero is not obtained by substituting $s=0$ into the closed form.
- [The Gaussian conserves total mass](../fick-diffusion/gauss-mass.md): integrating the nonnegative mass-one kernel against $0\le g\le1$ yields the required boundedness.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=113), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §3.1, Example 3.1.1 and its worked solution, pp. 103–104, using the convolution in Theorem 3.1.3, (3.1.14)–(3.1.17), p. 103, and the error-function normalization in (3.1.12), p. 102.
