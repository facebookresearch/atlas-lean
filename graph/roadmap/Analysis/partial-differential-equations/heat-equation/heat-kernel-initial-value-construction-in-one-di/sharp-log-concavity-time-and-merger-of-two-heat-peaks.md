# Sharp log-concavity time and merger of two heat peaks

Fix $\kappa>0$. Let $\mu$ be a nonzero finite positive Borel measure supported in $[a,a+D]$, $D>0$. Its line heat profile at time $t>0$ is

$$
 u(t,x)=\frac1{\sqrt{4\pi\kappa t}}\int e^{-(x-y)^2/(4\kappa t)}\,d\mu(y).
$$

For every $x$,

$$
 \partial_x^2\log u(t,x)\le -\frac1{2\kappa t}+\frac{D^2}{16\kappa^2t^2}.
$$

Equality holds exactly when $\mu$ is supported on the two endpoints with positive masses and their Gaussian-weighted contributions at $(t,x)$ are equal. Thus $T=D^2/(8\kappa)$ is the **least time guaranteeing log-concavity for all such initial measures**, including $t=T$. For every pair of positive endpoint masses the bound is attained at one spatial point at each positive time, so log-concavity begins precisely at $T$ for those data.

For the two-atom case let $m_-,m_+$ be the left and right masses, $\eta=\tfrac12\log(m_+/m_-)$, and $b=T/t$. For $b\ge1$ define

$$
 q(b)=\sqrt{1-1/b},\qquad H(b)=bq(b)-\operatorname{artanh}q(b).
$$

There is a unique $b_*\ge1$ with $H(b_*)=|\eta|$. The heat profile has two local maxima separated by a local minimum for $0<t<T/b_*$, and a single local maximum for $t\ge T/b_*$. For unequal masses, $b_*>1$: at the merger time there is also a stationary inflection on the side of the smaller mass. For equal masses $b_*=1$, and at the merger time the midpoint is the only stationary point, a quartically flat maximum. Thus losing a peak and becoming log-concave occur at different times whenever the masses are unequal.

## Depends on

- [Fundamental solution of the heat equation](../heat-kernel.md): the kernel is the mass-one line Gaussian at time $\kappa t$. Its convolution with the positive measure is strictly positive at every $x$, so the logarithm is well-defined.
- [Log-concave function on $\mathbb{R}^d$](../../../../Probability/distributions/discrete/convolution-of-discrete-log-concave-distribution/is-log-concave-function.md): for a positive twice differentiable function on the line the multiplicative interpolation inequality defining log-concavity is exactly concavity of its logarithm, equivalently a nonpositive second derivative everywhere.

## Proof depends on

- [Fubini's theorem for iterated integrals](../../../../MeasureTheory/integration/iterated-integrals/integral-integral-swap.md): this convolution has initial trace $\mu$: for each bounded continuous test $\varphi$, Fubini and Gaussian rescaling give its integral against $u(t,x)dx$ as $\int\!\int \varphi(y+\sqrt{2\kappa t}\,v)e^{-v^2/2}dv\,d\mu(y)/\sqrt{2\pi}$.
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): for each $y,v$ the translated test converges to $\varphi(y)$, and its magnitude is bounded by $\|\varphi\|_\infty$. Since the product of $\mu$ with the standard Gaussian is finite, the limit of the integral is $\int\varphi\,d\mu$. Differentiating the Gaussian also gives $u_t=\kappa u_{xx}$ at positive times.
- [Parameter derivative of an integral under a dominated derivative](../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md): let $\sigma^2=2\kappa t$ and form the probability $\nu_{t,x}$ by weighting $\mu$ with $e^{-(x-y)^2/(2\sigma^2)}$ and dividing by the integral of that weight. On compact neighborhoods with $t>0$, all needed derivatives of the kernel are bounded uniformly for $y\in[a,a+D]$ and hence integrable under $\mu$. Differentiation gives $u_x/u=(\mathbb E_\nu Y-x)/\sigma^2$ and $u_{xx}/u=\mathbb E_\nu[(Y-x)^2]/\sigma^4-1/\sigma^2$, where $Y(y)=y$. Subtracting $(u_x/u)^2$ leaves $-1/\sigma^2+\operatorname{Var}_\nu(Y)/\sigma^4$.
- [Weighted Bhatia–Davis inequality for real numbers](../../../inequalities/kantorovich-bhatia-davis-and-popoviciu-inequalit/weighted-bhatia-davis.md): the interval variance estimate extends from finite weights directly: if $v=\mathbb E_\nu Y$ and $c=a+D$, then $0\le\mathbb E_\nu[(Y-a)(c-Y)]=(v-a)(c-v)-\operatorname{Var}_\nu(Y)$. The product $(v-a)(c-v)$ is at most $D^2/4$, with equality only at the midpoint. Both steps are equalities exactly when $\nu$ assigns mass one half to each endpoint. Its weight is strictly positive throughout the interval, so this is precisely the stated condition on $\mu$. For any fixed positive endpoint masses, their weighted right/left ratio is $(m_+/m_-)\exp(D(x-a-D/2)/\sigma^2)$, increasing from zero to infinity. Thus the upper bound is attained at exactly one $x$ for those data. Its sign changes from positive to nonpositive at $T$, proving necessity as well as sufficiency of that threshold.
- [Derivative of the hyperbolic tangent](../../../special-functions/elementary-transcendental-functions/inverse-hyperbolic-functions/has-deriv-at-tanh.md): now put $z=(x-a-D/2)/(D/2)$ and hold $t$ fixed. Up to a positive factor independent of $z$, the two-atom profile is $e^{-bz^2/2}\cosh(bz+\eta)$. Its logarithmic derivative in $z$ is $b(\tanh(bz+\eta)-z)$, positive for $z\le-1$ and negative for $z\ge1$. In $(-1,1)$ it has the sign of $\eta-F_b(z)$, where $F_b(z)=\operatorname{artanh}z-bz$. In fact near a root $z_0$ the difference $\tanh(bz+\eta)-z$ is $\eta-F_b(z)$ times a smooth positive factor, by integrating $\tanh^\prime$ between $\operatorname{artanh}z$ and $bz+\eta$. Thus root multiplicities of the derivative are preserved.

The odd function $F_b$ ranges from $-\infty$ to $+\infty$ and has derivative $1/(1-z^2)-b$. If $b\le1$ it is strictly increasing (even at $b=1$ its derivative vanishes only at zero), so the unique stationary point is a maximum. For $b>1$ it increases to a local maximum $H(b)$ at $-q(b)$, decreases to $-H(b)$ at $q(b)$, and increases thereafter. Thus $|\eta|<H(b)$ gives three simple roots with successive signs of the profile derivative $+,-,+,-$. When $|\eta|>H(b)$ there is one simple maximum. If $|\eta|=H(b)>0$, there is one simple maximum and one double root at $z=-\operatorname{sgn}(\eta)q(b)$. The latter is double because $F_b^{\prime\prime}(z)=2z/(1-z^2)^2\ne0$ there. The profile therefore has vanishing first and second but nonzero third derivative there: this is a stationary inflection, not a second peak.
- [Mean value theorem for real functions](../../../real-functions/differential-calculus/mean-value-theorem.md): $H(1)=0$, and for $b>1$ the chain rule gives $H^\prime(b)=q(b)>0$ because $1/(1-q(b)^2)=b$. Since $q(b)\to1$, the mean value theorem implies $H(b)\to\infty$. This proves existence and uniqueness of $b_*$ and the stated time classification as $b=T/t$ decreases. In the remaining degenerate case $b=1,\eta=0$, the log profile differs from its midpoint value by $-z^2/2+\log\cosh z=-z^4/12+O(z^6)$ as $z\to0$, by the Taylor series. The profile itself divided by its midpoint value is $1-z^4/12+O(z^6)$; the strict single maximum is fourth order rather than an inflection.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=116), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §3.2.1, (3.2.2)–(3.2.3), printed p. 106, for the line Gaussian and its convolution formula for initial function data. The measure-data curvature estimate with equality, its sharp time threshold, and the two-source peak and degeneracy classifications are deductions here.
