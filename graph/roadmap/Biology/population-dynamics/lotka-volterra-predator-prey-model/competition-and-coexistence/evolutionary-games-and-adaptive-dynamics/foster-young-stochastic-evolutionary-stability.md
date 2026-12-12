# Foster-Young stochastically stable sets of evolutionary game dynamics

Adding small noise to the replicator dynamics yields a diffusion whose stationary distribution concentrates, as noise vanishes, on a stochastically stable set that may differ from the evolutionarily stable strategies.

Let $\dot x = F(x)$ be the replicator dynamics of a symmetric $n$-strategy game on the simplex $\Delta$, and consider the perturbed process $dX_t = F(X_t)\,dt + \sigma\,\Gamma(X_t)\,dW_t$ with $\sigma > 0$, a smooth matrix $\Gamma$ making the diffusion nondegenerate in the interior and keeping it in $\Delta$, so that for each $\sigma$ there is a unique stationary distribution $\mu_\sigma$.

**Theorem (Foster and Young, 1990).** The stochastically stable set $S^*$, the smallest compact set such that $\mu_\sigma(U) \to 1$ as $\sigma \to 0$ for every neighbourhood $U$ of $S^*$, exists, is contained in the set of rest points (and limit cycles) of the deterministic dynamics, and is characterized as the set of minima of the Freidlin–Wentzell potential built from the quasipotentials between attractors:

$$
\lim_{\sigma \to 0}\mu_\sigma(U) = 1 \quad \text{for every open } U \supseteq S^*.
$$

For games with several ESS, $S^*$ typically selects one of them (in $2 \times 2$ coordination games the risk-dominant equilibrium), so stochastic stability refines evolutionary stability.

## Depends on

None.

## Proof depends on

- [Freidlin–Wentzell large deviation principle](../../../../../Probability/large-deviations/multiscale-ldp-and-importance-sampling/freidlin-wentzell-small-noise-ldp/freidlin-wentzell-ldp-for-small-noise-sdes.md)
- [Freidlin–Wentzell quasipotential](../../../../../Probability/large-deviations/multiscale-ldp-and-importance-sampling/freidlin-wentzell-small-noise-ldp/quasipotential-and-freidlin-wentzell-hamilton-jacobi.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Stochastic replicator dynamics with small Brownian noise and its stationary distribution.
2. Small-noise asymptotics via Freidlin–Wentzell quasipotentials between attractors.
3. Definition and properties of stochastically stable sets and comparison with ESS.

## Sources

- [D. Foster and P. Young, *Stochastic evolutionary game dynamics*, Theor. Popul. Biol. 38 (1990), 219-232](https://doi.org/10.1016/0040-5809%2890%2990011-J)
