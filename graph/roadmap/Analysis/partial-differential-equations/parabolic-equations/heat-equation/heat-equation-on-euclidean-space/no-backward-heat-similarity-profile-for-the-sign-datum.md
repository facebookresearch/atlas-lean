# No self-similar backward heat flow has the sign function as its initial trace

There is no smooth real self-similar solution on $\mathbb R\times(0,\infty)$ of

$$u_t+u_{xx}=0,\qquad \lim_{t\downarrow0}u(x,t)=\frac{x}{|x|}\quad (x\ne0).$$

Here self-similarity means that for a real exponent $\beta$, $u(x,t)=s^\beta u(sx,s^2t)$ for every $s>0$. No initial value at the origin is used.

## Depends on

- [Scaled Sol](../fick-diffusion/scaled-sol.md): the parabolic dilation multiplies space by $s$ and time by $s^2$; the similarity hypothesis permits a scalar amplitude factor.
- [Similarity variable of the diffusion equation](../fick-diffusion/sim-var.md): the unit-scale variable on positive times is $\xi=x/\sqrt t$.

## Proof depends on

- [Chain rule for derivatives of functions of one variable over normed fields](../../../../calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md): the one-variable chain rule.
- [Integral of a derivative on an ordered interval](../../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): integrating a derivative over an interval.

## Expansion

A good expansion links:

- a page showing that a self-similar solution with the same nonzero finite initial trace at every $x>0$ has exponent $\beta=0$ and is a function $F(x/\sqrt t)$ of the similarity variable alone;
- a page for the backward profile equation $F''(\xi)=\tfrac\xi2F'(\xi)$ on $\mathbb R$ and its solutions $F(\xi)=a+c\int_0^\xi e^{v^2/4}\,dv$;
- a page showing that such a profile has a finite limit as $\xi\to+\infty$ only when $c=0$;
- [Sim Var invariant](../fick-diffusion/sim-var-invariant.md), for the invariance of the similarity variable under parabolic scaling;
- [Mean value theorem for real functions](../../../../real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md), for functions with zero derivative.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=135), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026). Chapter 3, Problem 16, printed p. 125, for the equation, the sign initial datum and the self-similar setting, which the book poses as an exercise; §3.1.2, (3.1.2) and Proposition 3.1.1, pp. 99–100, for the parabolic rescaling. The main result is derived here.
