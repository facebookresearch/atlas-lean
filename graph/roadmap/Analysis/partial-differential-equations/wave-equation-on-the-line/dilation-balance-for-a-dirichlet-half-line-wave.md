# Dilation balance for a Dirichlet wave on the half-line

Let $I$ be an open time interval, $c>0$ and $m\ge0$. Let $u(x,t)$ be real and $C^2$ up to $x=0$ on $[0,\infty)\times I$: $u$ and its partial derivatives of order at most two, taken for $x>0$, extend continuously to $x=0$, and values at $x=0$ mean these extensions. Suppose $u_{tt}-c^2u_{xx}+m^2u=0$ for $x>0$, and $u(0,t)=0$ for every $t\in I$. Assume $t\mapsto u_t(\cdot,t),\;cu_x(\cdot,t),\;mu(\cdot,t)$ are each continuous into $L^2((0,\infty),(1+x)\,dx)$. For the weighted functional

$$D(t)=\int_0^\infty\left[\frac{t}{2}(u_t^2+c^2u_x^2+m^2u^2)+x u_tu_x\right]dx$$

at each $t\in I$ one has $D^\prime(t)=\int_0^\infty (mu)^2\,dx$. Thus $D$ is conserved for the wave equation ($m=0$), and nondecreasing for the massive equation ($m>0$).

## Depends on

- [Continuous differentiability on a set](../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Proof depends on

- [Symmetry of mixed partial derivatives (Clairaut's theorem)](../../real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/iterated-partial-deriv-commute.md)
- [Product rule for partial derivatives](../../../Probability/stochastic-calculus/fokker-planck-equation/pderiv-mul.md)
- [Parameter derivative of a fixed-interval integral](../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-a-fixed-interval-integral.md)
- [Integral of a derivative on an ordered interval](../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)
- [Dominated convergence theorem along a countably generated filter](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Derivative of an interval integral at the upper endpoint](../../real-functions/integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md)

## Expansion

A good expansion links:

- A page stating the local energy and momentum balance laws $e_t=c^2p_x$ and $p_t=q_x$ for $u_{tt}-c^2u_{xx}+m^2u=0$ in one space dimension, where $e=\tfrac12(u_t^2+c^2u_x^2+m^2u^2)$, $p=u_tu_x$ and $q=e-m^2u^2$ (no page yet).
- A page stating that a function $C^1$ up to $x=0$ with $u(0,t)=0$ for all $t$ has $u_t(0,t)=0$ (no page yet).
- A page on smooth cutoffs $\chi_R$ equal to $1$ on $[0,R]$, vanishing beyond $2R$, with $|\chi_R^\prime|\le K/R$ (no page yet).
- A page stating that a continuous map into $L^2((0,\infty),(1+x)\,dx)$ has continuous squared norm and continuous squared $L^2(dx)$ norm (no page yet).
- [Dominated convergence theorem along a countably generated filter](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md), for removing the cutoff.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=102), snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Problems to Section 2.7, Problems 6 and 9, printed pp. 92–93, for the setting: the Dirichlet problem on the half-line, with a positive mass parameter (written $a$) in Problem 6 and none in Problem 9, and the weighted functional. Continuity in the weighted $L^2$ space is a hypothesis of this page, not a condition stated in either problem. The main result is derived here.
