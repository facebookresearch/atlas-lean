# Du-Matsuzawa-Zhou theorem on the sharp spreading speed and bounded front shift in one-dimensional free-boundary invasion problems

For the one-dimensional reaction–diffusion invasion problem with two Stefan free boundaries, a spreading solution has fronts moving at the semi-wave speed $c^*$ with bounded shifts, $h(t) - c^*t$ and $g(t) + c^*t$ converging, and converges to the semi-wave profile near each front.

Let $\mu > 0$ and $f \in C^1([0, \infty))$ with $f(0) = f(1) = 0$, $f'(0) > 0$, $f'(1) < 0$, $f > 0$ on $(0, 1)$ and $f < 0$ on $(1, \infty)$, a monostable case of the class treated in the source. Consider $u_t = u_{xx} + f(u)$ for $g(t) < x < h(t)$, with $u(t, g(t)) = u(t, h(t)) = 0$, $g'(t) = -\mu u_x(t, g(t))$, $h'(t) = -\mu u_x(t, h(t))$, and admissible initial data $u_0 > 0$ on $(g_0, h_0) = (-h_0, h_0)$ as in the source. Let $c^* > 0$ and $q^*$ be the unique semi-wave: $q^{*\prime\prime} - c^*q^{*\prime} + f(q^*) = 0$ on $(0, \infty)$, $q^*(0) = 0$, $q^*(\infty) = 1$, $q^{*\prime} > 0$, with $\mu q^{*\prime}(0) = c^*$.

**Theorem (Du–Matsuzawa–Zhou 2014).** Under the hypotheses above, if spreading occurs ($h(t) \to \infty$ and $g(t) \to -\infty$), there are constants $H_\infty, G_\infty \in \mathbb{R}$ such that

$$
\lim_{t \to \infty}\left( h(t) - c^*t \right) = H_\infty, \qquad \lim_{t \to \infty}\left( g(t) + c^*t \right) = G_\infty,
$$

and $\sup_{0 \le x \le h(t)} \lvert u(t, x) - q^*(h(t) - x)\rvert \to 0$ and $\sup_{g(t) \le x \le 0} \lvert u(t, x) - q^*(x - g(t))\rvert \to 0$ as $t \to \infty$. The fronts therefore have no logarithmic delay in one dimension, in contrast with the fixed-domain Cauchy problem. Whether spreading or vanishing occurs is decided by the logistic free-boundary dichotomy.

## Depends on

None.

## Proof depends on

- [Du-Lin spreading-vanishing dichotomy for the diffusive logistic equation with a free boundary](du-lin-spreading-vanishing-dichotomy-free-boundary.md)
- [Weak maximum principle for the heat equation](../../../../Analysis/partial-differential-equations/heat-equation/exists-mem-parabolic-boundary-is-max-on.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. One-dimensional double free-boundary problem with Stefan conditions and the semi-wave solution
2. Super- and sub-solutions built from the semi-wave with exponentially small corrections
3. Convergence of the front shifts and of the profile near each front

## Sources

- [Y. Du, H. Matsuzawa and M. Zhou, *Sharp Estimate of the Spreading Speed Determined by Nonlinear Free Boundary Problems*, SIAM J. Math. Anal. 46 (2014), 375-396](https://doi.org/10.1137/130908063)
