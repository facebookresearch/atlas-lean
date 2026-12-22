# Diffusivity and order of similarity fronts

Consider source-free diffusion on the whole line,

$$u_t=(D(u)u_x)_x,\qquad 0<d_-\le D(p)\le d_+\quad(0\le p\le1),$$

where $D$ is continuous and depends on the **level** $p$, not on position. Fix an interface $m\in\mathbb R$ and an observation age $t_*>0$. There is exactly one nondecreasing similarity front with limits zero and one, of the form

$$u(x,t)=F\!\left(m+(x-m)\sqrt{t_*/t}\right),\qquad t>0.$$

Here $F$ is $C^1$ and its flux factor $D(F)F'$ is $C^1$; no derivative of $D$ is required. The trace at $t\downarrow0$ is the step from zero to one at $m$, pointwise away from the jump. The uniqueness assertion is within this similarity class. The snapshot $F(x)=u(x,t_*)$ is the distribution function of its gradient law $F'(x)\,dx$, which has strictly positive density. Let $Q:(0,1)\to\mathbb R$ be its inverse.

**Forward and inverse in level coordinates.** There is a unique $J\in C[0,1]\cap C^2(0,1)$, positive on $(0,1)$, satisfying

$$-J(p)J''(p)=2t_*D(p),\qquad J(0)=J(1)=0.$$

The forward construction is $Q=m-J'$, $F=Q^{-1}$. Conversely the snapshot gives

$$m=\int_0^1 Q(s)\,ds,\qquad J(p)=\int_0^p(m-Q(s))\,ds,\qquad D(p)=\frac{J(p)Q'(p)}{2t_*}.$$

More precisely, among $C^1$ snapshots $F:\mathbb R\to(0,1)$ with $F'>0$ and limits $0,1$, the exact range test is that $Q$ be absolutely integrable and $JQ'$ extend continuously to $[0,1]$ with strictly positive endpoint and interior values. If particular bounds $d_-,d_+$ are prescribed, that extension divided by $2t_*$ must lie between them. With unknown age and no separate calibration of $D$, the interface and the product $t_*D$ are identifiable: changing age to $s>0$ and diffusivity to $(t_*/s)D$ gives exactly the same snapshot, and these are all ambiguities.

**Spread and comparison.** The variance of the gradient law is $2t_*\int_0^1 D(p)\,dp$. At the same interface and age, $D_1\le D_2$ implies that the first gradient law is smaller than the second in convex order. If the diffusivities differ somewhere, then for $X$ distributed by the gradient law, each put expectation $\mathbb E[(k-X)_+]$ is strictly smaller for the first law, at every $k\in\mathbb R$. In particular the gradient law lies in convex order between $N(m,2t_*d_-)$ and $N(m,2t_*d_+)$. These are comparisons of spreads, not a pointwise order of temperatures. The converse fails: convex order can hold even when the two diffusivities cross.

## Depends on

- [The quantile function as a generalized inverse of the cdf](../../../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/quantile-function/cdf-quantile-le-iff.md): $Q$ is the spatial position at which the front reaches level $p$. Once $F'>0$, its inverse is the ordinary quantile: the length of $\{p:Q(p)\le x\}$ is $F(x)$. Thus integration against the gradient law amounts to integrating functions of $Q(p)$ over the unit interval.
- [Convex order of probability measures on the line](../../../../../Probability/correlation-inequalities/convex-order-and-martingale-couplings/convex-order.md): for probability laws with finite first moments, convex order compares expectations of convex functions. Affine tests force equal means, so the two interfaces must be aligned for the stated comparison.

## Proof depends on

- [Fundamental theorem of calculus for absolutely continuous functions](../../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md)
- [Standard Gaussian density function](../../../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/multivariate-normal-distribution/gaussian-density/std-gaussian-pdfreal.md)
- [Picard–Lindelöf theorem with an explicit existence interval](../../../../ordinary-differential-equations/existence-and-uniqueness-of-solutions/picard-iteration/picard-lindelof-theorem.md)
- [Arzelà–Ascoli in C([0,1])](../../../../../Probability/convergence-of-measures/tightness-in-c-0-1-from-a-modulus-of-continuity/is-compact-closure-of-bounded-equicontin.md)
- [Convex order, measure order and convergence through potential functions](../../../../../Probability/correlation-inequalities/convex-order-and-martingale-couplings/convex-order-through-potential-functions.md)

## Expansion

A good expansion links pages for:

- Existence and comparison for the singular quantile boundary-value problem.
- Reconstruction of the product of age and diffusivity from one observed front.
- The integrated-quantile inequalities that characterise convex order.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=28), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §1.4.2, Example 1.4.4, (1.4.8), printed p. 18, for the source-free flux balance; §3.B, Example 3.B.1, Condition 3.B.1 and (3.B.5), printed p. 116, for the constant-coefficient heat profile with different fixed endstates. The concentration-dependent model is specified here. The main result is derived here.
