# Du-Lin spreading-vanishing dichotomy for the diffusive logistic equation with a free boundary

For the diffusive logistic equation with a Stefan-type free boundary, every population either spreads to the whole half-line at an asymptotic speed below $2\sqrt{ad}$ or vanishes inside the critical length $(\pi/2)\sqrt{d/a}$.

Let $a, b, d, \mu, h_0 > 0$ and consider $u_t = du_{xx} + u(a - bu)$ for $0 < x < h(t)$, $u_x(t, 0) = 0$, $u(t, h(t)) = 0$, $h'(t) = -\mu u_x(t, h(t))$, $h(0) = h_0$, with $u_0 \in C^2([0, h_0])$, $u_0'(0) = 0$, $u_0(h_0) = 0$ and $u_0 > 0$ on $[0, h_0)$. The problem has a unique global solution with $h$ increasing; let $h_\infty = \lim_{t \to \infty} h(t) \in (h_0, \infty]$.

**Theorem (Du–Lin 2010).** Under the hypotheses above exactly one of the following holds: spreading, $h_\infty = \infty$ and $u(t, \cdot) \to a/b$ locally uniformly on $[0, \infty)$; or vanishing, $h_\infty \le \tfrac{\pi}{2}\sqrt{d/a}$ and $\max_{[0, h(t)]} u(t, \cdot) \to 0$. In the spreading case

$$
\lim_{t \to \infty} \frac{h(t)}{t} = k_0 \in \left( 0, 2\sqrt{ad} \right),
$$

where $k_0$ is the unique speed of the semi-wave problem. If $h_0 \ge \tfrac{\pi}{2}\sqrt{d/a}$ spreading always occurs; otherwise there is $\mu^* > 0$ such that spreading occurs if and only if $\mu > \mu^*$.

## Depends on

None.

## Proof depends on

- [Weak maximum principle for the heat equation](../../../../Analysis/partial-differential-equations/heat-equation/exists-mem-parabolic-boundary-is-max-on.md)
- [Hopf's boundary-point lemma](../../../../Analysis/partial-differential-equations/weak-solutions-of-elliptic-equations/elliptic-fredholm-regularity-and-maximum-principles/hopf-boundary-point-lemma.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Free-boundary logistic model, well-posedness and monotonicity of the front
2. Dichotomy via comparison with the critical patch length
3. Semi-wave problem and the asymptotic spreading speed

## Sources

- [Y. Du and Z. Lin, *Spreading-Vanishing Dichotomy in the Diffusive Logistic Model with a Free Boundary*, SIAM J. Math. Anal. 42 (2010), 377-405](https://doi.org/10.1137/090771089)
