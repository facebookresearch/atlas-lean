# Finite-mass similarity profiles for diffusion with a power-law coefficient

Consider $u_t=(u^m u_x)_x$ on $\mathbb R\times(0,\infty)$. Fix $m>-2$ with $m\ne0$, put $a=1/(m+2)$, and take $C>0$. There is a nonnegative solution with finite, nonzero mass of the form $u(x,t)=t^{-a}F(xt^{-a})$, where

$$
 F(\xi)=\begin{cases}
 \big(C-\tfrac{ma}{2}\xi^2\big)_+^{1/m},&m>0,\\
 \big(C+\tfrac{|m|a}{2}\xi^2\big)^{1/m},&-2<m<0.
 \end{cases}
$$

Here $s_+=\max(s,0)$. In the positive-power case the profile has compact support and the equation holds weakly across its moving edges. In the negative-power case the profile is positive on the whole line and satisfies the equation classically for positive time. In either case $\int_{\mathbb R}u(x,t)\,dx=\int_{\mathbb R}F(\xi)\,d\xi$.

## Depends on

- [Test function on an open set](../../weak-solutions-of-elliptic-equations/is-test-function-on.md): in the weak assertion the spacetime test $\varphi$ is smooth with compact support in $\mathbb R\times(0,\infty)$; the equation means $\iint (u\varphi_t-u^m u_x\varphi_x)\,dx\,dt=0$.
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): finite mass means $F\in L^1(\mathbb R)$ for the nonnegative profile, with ordinary Lebesgue measure.

## Proof depends on

- [Chain rule for derivatives of functions of one variable over normed fields](../../../calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md): for a trial $t^{-a}F(xt^{-b})$ constant nonzero mass requires $a=b$. Matching powers of time gives $a+1=(m+1)a+2b$, hence $a=1/(m+2)$. In the positive region choose the integration constant zero in $(F^m F^\prime)^\prime=-a(\xi F)^\prime$. This gives $(F^m)^\prime=-ma\xi$. The displayed profiles therefore obey $F^m F^\prime=-a\xi F$, with no division by $F$ at a zero. For negative $m$ all powers are smooth and the tail decays as a constant times $|\xi|^{2/m}$, integrable because $2/m<-1$. For positive $m$ the extension by zero is continuous and locally absolutely continuous: near either edge its derivative on the inside is bounded by a constant times the distance to that edge raised to $1/m-1>-1$. Its flux tends to zero there. In both cases the change of variable $x=t^a\xi$ gives the mass.
- [Fubini's theorem for iterated integrals](../../../../MeasureTheory/integration/iterated-integrals/integral-integral-swap.md): the flux law gives $u^m u_x=-a(x/t)u$ almost everywhere, including the zero region for $m>0$. After the spatial change of variable the weak test integral becomes $\int_{\mathbb R}F(\xi)\int_0^\infty \tfrac{d}{dt}\varphi(t^a\xi,t)\,dt\,d\xi$. Fubini applies: time on the test support stays bounded away from zero and infinity, and the support of its derivatives restricts $\xi$ to a bounded interval.
- [Integral of a derivative on an ordered interval](../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): for each fixed $\xi$ the function $t\mapsto\varphi(t^a\xi,t)$ vanishes at both ends of a time interval containing the support. Its total derivative integrates to zero. This verifies the weak equation without taking a classical second derivative at a free boundary.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=134), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Problems to Chapter 3, Problem 11, printed p. 124. Finding a self-similar solution with finite spatial integral for the displayed nonlinear diffusion is posed as an exercise in Problem 11; the profiles solve it in the indicated parameter ranges. See also Appendix 3.B, Example 3.B.1, p. 116 for the similarity substitution in the linear heat equation.
