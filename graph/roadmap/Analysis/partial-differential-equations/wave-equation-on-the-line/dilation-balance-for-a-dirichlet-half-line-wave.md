# Dilation balance for a Dirichlet wave on the half-line

Let $c>0$, $m\ge0$ and let $u$ be a real $C^2$ solution up to the end of the half-line of $u_{tt}-c^2u_{xx}+m^2u=0$, with $u(0,t)=0$. Suppose $u_t,cu_x,mu$ are continuous in time with values in $L^2((0,\infty),(1+x)\,dx)$. For the weighted functional

$$D(t)=\int_0^\infty\left[\frac{t}{2}(u_t^2+c^2u_x^2+m^2u^2)+x u_tu_x\right]dx$$

one has $D^\prime(t)=\int_0^\infty (mu)^2\,dx$. Thus $D$ is conserved for the wave equation ($m=0$), and nondecreasing for the massive equation ($m>0$).

## Depends on

- [Continuous differentiability on a set](../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): first and second derivatives in the identity are classical, with their continuous boundary traces.
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): the weighted hypothesis controls the spatial first moment of each squared energy component and, by $2|ab|\le a^2+b^2$, the mixed term.

## Proof depends on

- [Symmetry of mixed partial derivatives (Clairaut's theorem)](../../real-functions/multivariable-calculus/partial-derivatives-and-symmetry-of-mixed-partia/iterated-partial-deriv-commute.md): write $e=(u_t^2+c^2u_x^2+m^2u^2)/2$ and $q=e-m^2u^2$. Using the PDE and the product rule gives $e_t=c^2(u_tu_x)_x$ and $(u_tu_x)_t=q_x$. Therefore $d=te+xu_tu_x$ satisfies $d_t=(mu)^2+J_x$, where $J=tc^2u_tu_x+xq$. The Dirichlet trace gives $u_t(0,t)=0$, hence $J(0,t)=0$.
- [Parameter derivative of a fixed-interval integral](../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-a-fixed-interval-integral.md): choose a smooth cutoff $0\le\chi_R\le1$ equal to one on $[0,R]$, zero on $[2R,\infty)$, with $|\chi_R^\prime|\le C/R$. The time derivative of $\int\chi_R d$ can be taken inside on $[0,2R]$. Integration by parts yields $\int\chi_R(mu)^2-\int\chi_R^\prime J$.
- [Integral of a derivative on an ordered interval](../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): integrate the cutoff identity between any two times. On that compact time interval $|J|\le C_t(1+x)e$ with a common finite constant, and $\int(1+x)e$ is uniformly bounded by the time continuity assumption. Thus $|\int\chi_R^\prime J|=O(1/R)$ uniformly.
- [Dominated convergence theorem along a countably generated filter](../../../MeasureTheory/integration/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): let $R$ tend through the positive integers. The endpoint integrands are dominated by a time-dependent constant times $(1+x)e$ at each endpoint; the mass integrands on the time slab are dominated by $(mu)^2$, integrable there by the uniform energy bound. Passing to the limit gives $D(t)-D(s)=\int_s^t\int_0^\infty(mu)^2\,dx\,d\tau$.
- [Derivative of an interval integral at the upper endpoint](../../real-functions/integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md): the squared $L^2$ norm of $mu$ is continuous in time by hypothesis, so differentiating the time integral gives the stated derivative.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=102), snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Problems to Section 2.7, Problems 6 and 9, printed pp. 92–93. Determining the sign of the weighted energy derivative is posed as an exercise in each problem. They use the massive and massless equations respectively. The first-moment hypothesis above specifies when the integrations at infinity are justified.
