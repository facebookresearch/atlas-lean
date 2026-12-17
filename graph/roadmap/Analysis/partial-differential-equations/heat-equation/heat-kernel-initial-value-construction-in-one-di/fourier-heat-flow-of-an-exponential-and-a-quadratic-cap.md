# Fourier heat flow from an exponential profile and a quadratic cap

Consider the bounded classical solution on the line of $u_t=D u_{xx}$ for $t>0$, continuous up to the initial temperature $u(x,0)=g(x)$. For each of the two pairs $(D,g)$ below the solution has the cosine integral

$$u(x,t)=\frac1\pi\int_0^\infty W(\xi)e^{-D\xi^2t}\cos(x\xi)\,d\xi.$$

For $D=4$ and $g(x)=e^{-|x|}$, the weight is $W(\xi)=2/(1+\xi^2)$. For $D=1$ and $g(x)=\max(1-x^2,0)$, the weight is

$$W(\xi)=4\frac{\sin\xi-\xi\cos\xi}{\xi^3}\quad(\xi>0),\qquad W(0)=\frac43.$$

Here $\xi$ is angular frequency. Both formulas recover the continuous data also at their corners.

## Depends on

- [Classical time derivative](../../../function-spaces/sobolev-classes-on-space-time-cylinders/time-deriv.md): the time derivative is taken with position fixed; the second spatial derivative is taken with time fixed.
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md): the displayed cosine integrals use Lebesgue measure on the positive frequency half-line.

## Proof depends on

- [Integral of a derivative on an ordered interval](../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): for each even datum the full angular transform is $2\int_0^\infty g(v)\cos(\xi v)\,dv$. For the exponential, integrate $e^{(-1+i\xi)v}$ and take twice the real part. For the cap integrate twice by parts on $[0,1]$: for $\xi>0$ the result is $(4/\xi)\int_0^1 v\sin(\xi v)\,dv=4(\sin\xi-\xi\cos\xi)/\xi^3$. At zero integrate $2(1-v^2)$ directly.
- [Fourier inversion formula](../../../harmonic-analysis/fourier-transform/fourier-inv-fourier-eq.md): both inputs are continuous and integrable. Their weights are bounded near zero by the defining data integrals and are $O(\xi^{-2})$ at infinity. Inversion with the substitution $\xi=2\pi k$ and evenness therefore recovers $g$ everywhere with the prefactor $1/\pi$ on the half-line.
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): the integrable bound $|W|$ makes the solution bounded and gives a continuous trace by dominated convergence as $(x,t)\to(x_0,0)$. On a time neighborhood with $t\ge\delta>0$, differentiating once in time or twice in space introduces factors $-D\xi^2$ or $-\xi^2$. The difference quotients are dominated via the mean-value theorem by a constant times $|W|(1+\xi^2)e^{-D\delta\xi^2}$ there, justifying the derivatives and the heat equation.
- [Uniqueness for the heat equation under a Gaussian growth bound](../heat-equation-on-euclidean-space/uniqueness-under-gaussian-growth.md): time rescaling $s=Dt$ gives the unit-diffusivity equation. A bounded classical solution obeys the stated Gaussian growth bound, so no second bounded solution can have the same trace.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=217), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026). Finding these Fourier integrals is posed as an exercise in §5.3, Problem 5(b,c), printed p. 207. The cosine normalization is §5.1.3, (5.1.11)–(5.1.13), p. 179; the heat multiplier is §5.3.1, (5.3.1)–(5.3.5), p. 198.
