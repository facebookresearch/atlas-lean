# Freedman-Wolkowicz group defence: enrichment drives the predator to extinction

When prey exhibit group defence, enriching the prey's carrying capacity beyond the upper break-even density makes the predator-free state locally stable, so enrichment can drive the predator extinct.

Let $x' = xg(x, K) - yp(x)$, $y' = y(-d + cp(x))$ on $\mathbb{R}^2_+$ with $c, d > 0$, prey growth $g$ of logistic type with carrying capacity $K$ ($g(K, K) = 0$, $\partial_xg(K, K) < 0$), and a group-defence response $p \in C^1$ with $p(0) = 0$, $p' > 0$ on $(0, M)$ and $p' < 0$ on $(M, \infty)$. Assume $cp(M) > d$ and $\lim_{x \to \infty}cp(x) < d$, so the equation $cp(x) = d$ has exactly two roots $0 < x_1 < M < x_2$ with $cp < d$ on $(x_2, \infty)$.

**Theorem (Freedman and Wolkowicz, 1986).** If $K > x_2$, the prey-only equilibrium $(K, 0)$ is locally asymptotically stable, since its eigenvalues are $K\partial_xg(K, K) < 0$ and $-d + cp(K) < 0$; hence an open set of positive initial conditions leads to predator extinction:

$$
K > x_2 \implies \lim_{t \to \infty}\bigl(x(t), y(t)\bigr) = (K, 0) \ \text{for all positive initial data near } (K, 0).
$$

For $x_1 < K < x_2$ the equilibrium $(K, 0)$ is a saddle that the predator can invade. Thus, in contrast with Rosenzweig's paradox of enrichment, increasing $K$ beyond $x_2$ can lead to predator extinction rather than only destabilize coexistence.

## Depends on

None.

## Proof depends on

- [Lyapunov's direct method and Lyapunov's instability theorem](../../../../../Analysis/ordinary-differential-equations/lyapunov-s-direct-method/lyapunov-s-direct-method-and-lyapunov-s-instability-theorem.md)
- [Rosenzweig–MacArthur model: the paradox of enrichment](../../../../../Biology/population-dynamics/lotka-volterra-predator-prey-model/rosenzweig-macarthur-hopf-threshold-paradox-of-enrichment-and-chengs-u.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Group-defence (nonmonotone) functional responses and the two predator break-even densities under the tail condition.
2. Linearization at the prey-only equilibrium as a function of K.
3. Predator extinction from a neighbourhood of (K,0) for K beyond the upper break-even density, and comparison with the paradox of enrichment.

## Sources

- [H. I. Freedman and G. S. K. Wolkowicz, *Predator-prey systems with group defence: the paradox of enrichment revisited*, Bull. Math. Biol. 48 (1986), 493-508](https://doi.org/10.1016/s0092-8240%2886%2990004-2)
