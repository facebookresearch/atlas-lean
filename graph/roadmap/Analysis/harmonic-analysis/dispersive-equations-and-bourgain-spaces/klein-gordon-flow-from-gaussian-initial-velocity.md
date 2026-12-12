# Klein–Gordon flow from Gaussian initial velocity

Consider the one-dimensional Klein–Gordon equation $u_{tt}=u_{xx}-4u$ on the whole line with zero initial displacement and initial velocity $u_t(x,0)=e^{-x^2/2}$. Its classical solution is the cosine integral

$$u(x,t)=\sqrt{\frac{2}{\pi}}\int_0^\infty e^{-\xi^2/2}\cos(x\xi)\,\frac{\sin(t\sqrt{\xi^2+4})}{\sqrt{\xi^2+4}}\,d\xi.$$

Here $\xi$ is angular frequency. The $4$ in the equation enters the square root as a constant, not as a coefficient of $\xi^2$.

## Depends on

- [Classical time derivative](../../function-spaces/sobolev-classes-on-space-time-cylinders/time-deriv.md): the initial velocity is the time derivative at fixed position.
- [Bochner integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md): the real cosine integral is absolutely convergent with respect to Lebesgue measure.

## Proof depends on

- [Fourier transform of a Gaussian on a real inner product space](../time-frequency-representations/gaussian-fourier-transform.md): for the angular pair with forward factor $1/(2\pi)$ and inverse factor one, the velocity transforms to $(2\pi)^{-1/2}e^{-\xi^2/2}$. In the linked cycles convention take $b=1/2$ and $w=\xi/(2\pi)$, then divide by $2\pi$. At frequency $\xi$ the time equation is $v_{tt}=-(\xi^2+4)v$; with zero displacement its solution is the transformed velocity times $\sin(t\omega)/\omega$ for $\omega=\sqrt{\xi^2+4}$.
- [Fourier inversion formula](../fourier-transform/fourier-inv-fourier-eq.md): the angular inverse integrates $e^{ix\xi}$ times the frequency solution. The latter is even in $\xi$, so summing the two half-lines gives the stated factor $2/\sqrt{2\pi}$. At $t=0$ the sine vanishes, and differentiating it once gives the inverse transform of the Gaussian velocity.
- [Dominated convergence theorem along a countably generated filter](../../../MeasureTheory/integration/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): the differentiation just used, and both second derivatives in the equation, are justified by dominated convergence: $\omega\ge 2$, and each required differentiated integrand is bounded by a polynomial in $|\xi|$ times $e^{-\xi^2/2}$. The same bounds control the corresponding difference quotients by the mean-value theorem. Two time derivatives multiply the integrand by $-(\xi^2+4)$, whereas two space derivatives multiply it by $-\xi^2$, verifying the PDE.
- [Finite speed of propagation and domain of dependence for the wave equation](../../partial-differential-equations/riemann-problem-for-hyperbolic-systems/linear-hyperbolic-and-symmetric-systems/finite-speed-of-propagation-for-wave-equation.md): for uniqueness let $w$ be the difference of two classical solutions with the same data. The function $W(x,y,t)=w(x,t)\cos(2y)$ solves the ordinary wave equation $W_{tt}=W_{xx}+W_{yy}$ with zero data on the plane. The cone theorem gives $W=0$ at every positive time, and time reversal gives the same conclusion at negative times. Taking $y=0$ yields $w=0$; no transform of an arbitrary classical solution was assumed to exist.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=217), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026). Finding the Fourier-integral solution is posed as an exercise in §5.3, Problem 5(d), printed p. 207. See §5.2, Example 5.2.3, pp. 187–188, for the Gaussian transform and §5.3.8, p. 205, for the frequency-oscillator method for waves.
