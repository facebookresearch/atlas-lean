# Rectified flow marginal preservation and convex transport-cost reduction

The rectified flow ODE driven by $v^*(t, x) = \mathbb{E}[X_1 - X_0 \mid X_t = x]$ preserves the marginals of $X_t = (1-t) X_0 + t X_1$ and never increases expected convex transport cost $\mathbb{E}[c(Z_1 - Z_0)] \le \mathbb{E}[c(X_1 - X_0)]$.

Let $(X_0, X_1)$ be a coupling of two probability measures $(\pi_0, \pi_1)$ on $\mathbb{R}^d$ with finite second moments, and define the linear interpolation $X_t = (1 - t) X_0 + t X_1$ for $t \in [0, 1]$ with marginal law $\operatorname{Law}(X_t)$.

Define the conditional-expectation velocity field

$$
v^*(t, x) = \mathbb{E}\bigl[X_1 - X_0 \mid X_t = x\bigr],
$$

and suppose the rectified flow ODE $\dot{Z}_t = v^*(t, Z_t)$ initialized at $Z_0 \sim \pi_0$ admits a unique global solution $(Z_t)_{t \in [0, 1]}$ on $[0, 1]$ (with $v^*$ integrable along the path).

1. **Marginal preservation (Liu, Gong, and Liu, Theorem D.3).** For every $t \in [0, 1]$, $\operatorname{Law}(Z_t) = \operatorname{Law}(X_t)$; in particular, $(Z_0, Z_1)$ is a valid coupling of $(\pi_0, \pi_1)$.
2. **Convex transport-cost non-increase (Theorem D.5).** For every convex cost function $c : \mathbb{R}^d \to \mathbb{R}$ with $c(X_1 - X_0)$ integrable,

    $$
    \mathbb{E}\bigl[c(Z_1 - Z_0)\bigr] \le \mathbb{E}\bigl[c(X_1 - X_0)\bigr].
    $$

Marginal preservation follows by verifying for every test function $h \in C_c^\infty(\mathbb{R}^d)$ that $\frac{d}{dt}\mathbb{E}[h(X_t)] = \mathbb{E}[\nabla h(X_t)^\top v^*]$ via the tower property. Cost reduction applies Jensen's inequality twice — first to time averaging $Z_1 - Z_0 = \int_0^1 v^*(t, Z_t)\, dt$, then to the conditional expectation defining $v^*$:

$$
\mathbb{E}[c(Z_1 - Z_0)] \le \int_0^1 \mathbb{E}[c(v^*(t, Z_t))]\, dt = \int_0^1 \mathbb{E}[c(\mathbb{E}[X_1 - X_0 \mid X_t])]\, dt \le \mathbb{E}[c(X_1 - X_0)].
$$

## Depends on

- [Probability paths, flow maps, and the continuity equation](probability-path-and-continuity-equation.md)
- [Marginal velocity field generates the marginal probability path](marginal-velocity-field-generates-marginal-path.md)

## Proof depends on

- [Probability paths, flow maps, and the continuity equation](probability-path-and-continuity-equation.md)
- [Marginal velocity field generates the marginal probability path](marginal-velocity-field-generates-marginal-path.md)

## Sources

- X. Liu, C. Gong, and Q. Liu, *Flow straight and fast: learning to generate and transfer data with rectified flow*, Eleventh International Conference on Learning Representations (ICLR 2023), Section 3 and Appendix D (Theorems D.3 and D.5). <https://openreview.net/forum?id=XVjTT1nw5z>
