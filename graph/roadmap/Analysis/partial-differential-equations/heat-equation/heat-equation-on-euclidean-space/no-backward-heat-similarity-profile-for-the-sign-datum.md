# No self-similar backward heat flow has the sign function as its initial trace

There is no smooth real self-similar solution on $\mathbb R\times(0,\infty)$ of

$$u_t+u_{xx}=0,\qquad \lim_{t\downarrow0}u(x,t)=\frac{x}{|x|}\quad (x\ne0).$$

Here self-similarity means that for a real exponent $\beta$, $u(x,t)=s^\beta u(sx,s^2t)$ for every $s>0$. No initial value at the origin is used.

## Depends on

- [Scaled Sol](../fick-diffusion/scaled-sol.md): the parabolic dilation multiplies space by $s$ and time by $s^2$; the similarity hypothesis permits a scalar amplitude factor.
- [Similarity variable of the diffusion equation](../fick-diffusion/sim-var.md): the unit-scale variable on positive times is $\xi=x/\sqrt t$.

## Proof depends on

- [Chain rule for derivatives of functions of one variable over normed fields](../../../calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md): at any fixed $x>0$, passing to the initial trace in the scaling relation gives $1=s^\beta$ for every $s>0$, hence $\beta=0$. Taking $s=t^{-1/2}$ gives $u(x,t)=F(x/\sqrt t)$ with $F(\xi)=u(\xi,1)$. Differentiating at fixed $x$ and at fixed $t$ yields $u_t=-\xi F^\prime/(2t)$ and $u_{xx}=F^{\prime\prime}/t$, so the backward sign gives $F^{\prime\prime}=(\xi/2)F^\prime$.
- [Integral of a derivative on an ordered interval](../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): the derivative of $e^{-\xi^2/4}F^\prime(\xi)$ is zero. Thus $F(\xi)=a+c\int_0^\xi e^{v^2/4}\,dv$ for constants $a,c$. The trace at $x=1$ demands $F(+\infty)=1$; since the integrand is at least one, this forces $c=0$. The resulting constant profile cannot have limit $-1$ at the opposite end as required by $x=-1$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=135), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026). Finding the smooth self-similar solution, without a standard heat IVP formula, is posed as an exercise in Chapter 3, Problem 16, printed p. 125. The parabolic rescaling comes from §3.1.2, (3.1.2) and Proposition 3.1.1, pp. 99–100.
