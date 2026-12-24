# Finite-mass similarity profiles for diffusion with a power-law coefficient

Consider $u_t=(u^m u_x)_x$ on $\mathbb R\times(0,\infty)$. Fix $m>-2$ with $m\ne0$, put $a=1/(m+2)$, and take $C>0$. There is a nonnegative solution with finite, nonzero mass of the form $u(x,t)=t^{-a}F(xt^{-a})$, where

$$
 F(\xi)=\begin{cases}
 \big(C-\tfrac{ma}{2}\xi^2\big)_+^{1/m},&m>0,\\
 \big(C+\tfrac{|m|a}{2}\xi^2\big)^{1/m},&-2<m<0.
 \end{cases}
$$

Here $s_+=\max(s,0)$, and $s_+^{1/m}$ means $(s_+)^{1/m}$. In the positive-power case the profile vanishes exactly outside $(-\xi_0,\xi_0)$, where $\xi_0=\sqrt{2C/(ma)}$, so $u(\cdot,t)$ has compact support, and the equation holds weakly across the moving edges $x=\pm\xi_0t^a$ in this sense: $u$ is continuous on $\mathbb R\times(0,\infty)$; off these two curves $u_x$ exists and $u^mu_x=-a(x/t)\,u$, which is locally bounded; and $\iint(u\varphi_t-u^mu_x\varphi_x)\,dx\,dt=0$ for every smooth $\varphi$ with compact support in $\mathbb R\times(0,\infty)$. In the negative-power case the profile is positive on the whole line and satisfies the equation classically for positive time. In either case $\int_{\mathbb R}u(x,t)\,dx=\int_{\mathbb R}F(\xi)\,d\xi$.

## Depends on

- [Test function on an open set](../../../elliptic-equations/weak-solutions-of-elliptic-equations/is-test-function-on.md)
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Proof depends on

- [Chain rule for derivatives of functions of one variable over normed fields](../../../../calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md)
- [Fubini's theorem for iterated integrals](../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)
- [Integral of a derivative on an ordered interval](../../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)

## Expansion

A good expansion links:

- Weak solution of $u_t=(u^mu_x)_x$ in the flux form used in the statement: tested against smooth functions with compact support in $\mathbb R\times(0,\infty)$.
- Similarity reduction: derivatives of $u(x,t)=t^{-a}F(xt^{-a})$ in $x$ and $t$ where $F>0$, turning the equation into an ordinary differential equation for $F$.
- First integral of the profile equation: $F^mF'=-a\xi F$ wherever $F>0$.
- The weak identity across the moving edges $x=\pm\xi_0t^a$ for the profile with compact support ($m>0$).
- Integrability of $F$ on $\mathbb R$ in both cases, and conservation of the mass $\int_{\mathbb R}u(x,t)\,dx=\int_{\mathbb R}F(\xi)\,d\xi$ by the substitution $\xi=xt^{-a}$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=134), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Problems to Chapter 3, Problem 11, printed p. 124, for the equation on the line and the problem, posed there as an exercise, of finding a self-similar solution with finite spatial integral; Appendix 3.B, Example 3.B.1, p. 116, for the similarity substitution in the linear heat equation.

- J. L. Vázquez, *The mathematical theories of diffusion: nonlinear and fractional diffusion*, Lecture Notes in Math. 2186 (2017), 205–278, §4.4, (4.6), p. 25, and §5.1, p. 33 of arXiv:1706.08241v1. The one-dimensional Barenblatt profile for porous-medium diffusion gives the branch with positive coefficient exponent; its fast-diffusion counterpart gives the branch with exponent between minus one and zero. The survey uses the power $m+1$ of $u$ rather than the power $m$ multiplying its gradient. In this convention the coefficient $ma/2$, the range $-2<m\le-1$, and the weak formulation across the moving edges are derived here.
