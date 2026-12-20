# Translated heat steps integrated against the data derivative

Let $k>0$ and let $g:\mathbb R\to\mathbb R$ be smooth with $g(-\infty)=0$ and $g'\in L^1(\mathbb R)$. For the Gaussian $G(\cdot,t)$ of diffusivity $k$ and its primitive $U(x,t)=\int_{-\infty}^x G(y,t)\,dy$, the heat solution constructed from these data has, for $t>0$, the two representations

$$v(x,t)=\int_{\mathbb R} U(x-y,t)g'(y)\,dy=\int_{\mathbb R}G(x-y,t)g(y)\,dy.$$

It solves $v_t=kv_{xx}$ and $v(x,t)\to g(x)$ as $t\downarrow0$ at each $x$. The first expression superposes translated step solutions, rather than translated point-source kernels.

## Depends on

- [Gaussian solution of the diffusion equation on the line](../../fick-diffusion/gauss.md)
- [Bochner integral](../../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [The heat solution at positive times](../heat-solution-of-pos.md)

## Proof depends on

- [Gaussian primitive for a step on the line](gaussian-primitive-for-a-step-on-the-line.md): each translated profile solves the heat equation and converges to the translated indicator away from its single jump.
- [Integral of a derivative on an ordered interval](../../../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): integrate the product $U(x-y,t)g(y)$ by parts on finite intervals, with $\partial_y U(x-y,t)=-G(x-y,t)$. On the far left $g$ tends to zero; on the right $U(x-y,t)$ tends to zero while $g$ is bounded by $\|g'\|_1$. Thus both endpoint terms disappear.
- [Dominated convergence theorem along a countably generated filter](../../../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): $0\le U\le1$, so $|g'|$ dominates the step superposition. Its initial limit is $\int_{-\infty}^x g'(y)\,dy=g(x)$; the value at $y=x$ has no effect.
- [Parameter derivative of an integral under a dominated derivative](../../../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md): on compact positive-time intervals the first two spatial derivatives and the first time derivative of the translated step profiles are uniformly bounded, by their Gaussian formulas. Multiplication by the integrable data derivative gives a common integrable majorant.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=113), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §3.1, (3.1.13), the translated-step integral and integration by parts immediately following it, and Theorem 3.1.3, (3.1.14)–(3.1.17), p. 103; Proposition 3.1.2, p. 102. The integrable-derivative hypothesis makes the superposition and limiting integration by parts absolutely convergent.
