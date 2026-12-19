# Sharp log-concavity time and merger of two heat peaks

Fix $\kappa>0$. Let $\mu$ be a nonzero finite positive Borel measure supported in $[a,a+D]$, $D>0$. Its line heat profile at time $t>0$ is

$$
 u(t,x)=\frac1{\sqrt{4\pi\kappa t}}\int e^{-(x-y)^2/(4\kappa t)}\,d\mu(y).
$$

For every $x$,

$$
 \partial_x^2\log u(t,x)\le -\frac1{2\kappa t}+\frac{D^2}{16\kappa^2t^2}.
$$

Equality holds exactly when $\mu$ is supported on the two endpoints with positive masses, $m_-$ at $a$ and $m_+$ at $a+D$, and their Gaussian-weighted contributions at $(t,x)$ are equal: $m_-e^{-(x-a)^2/(4\kappa t)}=m_+e^{-(x-a-D)^2/(4\kappa t)}$. Thus $T=D^2/(8\kappa)$ is the **least time guaranteeing log-concavity for all such initial measures**, including $t=T$. For every pair of positive endpoint masses the bound is attained at one spatial point at each positive time, so log-concavity begins precisely at $T$ for those data.

For the two-atom case let $m_-,m_+$ be the left and right masses, $\eta=\tfrac12\log(m_+/m_-)$, and $b=T/t$. For $b\ge1$ define

$$
 q(b)=\sqrt{1-1/b},\qquad H(b)=bq(b)-\operatorname{artanh}q(b).
$$

There is a unique $b_*\ge1$ with $H(b_*)=|\eta|$. The heat profile has two local maxima separated by a local minimum for $0<t<T/b_*$, and a single local maximum for $t\ge T/b_*$. For unequal masses, $b_*>1$: at the merger time there is also a stationary inflection on the side of the smaller mass. For equal masses $b_*=1$, and at the merger time the midpoint is the only stationary point, a quartically flat maximum. Thus losing a peak and becoming log-concave occur at different times whenever the masses are unequal.

## Depends on

- [Fundamental solution of the heat equation](../heat-kernel.md)
- [Log-concave function on $\mathbb{R}^d$](../../../../Probability/distributions/discrete/convolution-of-discrete-log-concave-distribution/is-log-concave-function.md)

## Proof depends on

- [Parameter derivative of an integral under a dominated derivative](../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md)
- [Weighted Bhatia–Davis inequality for real numbers](../../../inequalities/kantorovich-bhatia-davis-and-popoviciu-inequalit/weighted-bhatia-davis.md)
- [Derivative of the hyperbolic tangent](../../../special-functions/elementary-transcendental-functions/inverse-hyperbolic-functions/has-deriv-at-tanh.md)
- [Mean value theorem for real functions](../../../real-functions/differential-calculus/mean-value-theorem.md)

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=116), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §3.2.1, (3.2.2)–(3.2.3), printed p. 106, for the line Gaussian and its convolution formula for initial function data, the convention used above with the measure $\mu$ as initial data. The main result is derived here.
