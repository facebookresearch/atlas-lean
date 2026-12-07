# Kac's telegrapher equation and its diffusive scaling limit

The probability density of the one-dimensional run-and-tumble process satisfies the damped hyperbolic telegrapher PDE $\partial_t^2 P + 2\gamma\,\partial_t P = v^2 \partial_x^2 P$, which converges in the diffusive scaling limit $v, \gamma \to \infty$ with $v^2 / (2\gamma) = D$ to Brownian motion.

Let $(X_t, \sigma_t)_{t \ge 0}$ be a 1D run-and-tumble process with speed $v > 0$ and tumble rate $\gamma > 0$.

**Coupled forward system and telegrapher equation.** If $(X_0, \sigma_0)$ has a smooth initial density $(P_+(x, 0), P_-(x, 0))$ on $\mathbb{R} \times \{-1, +1\}$, then the directional densities $P_\pm(x, t)$ satisfy the first-order hyperbolic system

$$
\partial_t P_+ = -v\,\partial_x P_+ - \gamma P_+ + \gamma P_-, \qquad \partial_t P_- = v\,\partial_x P_- + \gamma P_+ - \gamma P_-,
$$

and eliminating $P_+ - P_-$ shows that the marginal density $P = P_+ + P_-$ satisfies the **telegrapher equation**

$$
\partial_t^2 P + 2\gamma\,\partial_t P = v^2 \partial_x^2 P.
$$

**Kac's representation and diffusive scaling limit.** For a deterministic initial position $X_0 = x_0 \in \mathbb{R}$, symmetric initial velocity $\mathbb{P}(\sigma_0 = \pm 1) = \frac{1}{2}$, and any test function $\varphi \in C_b^2(\mathbb{R})$, the expectation $u(x, t) = \mathbb{E}[\varphi(x + X_t - x_0)]$ solves the telegrapher equation with initial data $u(x, 0) = \varphi(x)$ and $\partial_t u(x, 0) = 0$. Letting $v, \gamma \to \infty$ while holding $D = v^2 / (2\gamma) > 0$ fixed, $(X_t)_{t \in [0, T]}$ converges weakly in $C([0, T])$ to $x_0 + \sqrt{2D}\,B_t$, and $u(x, t)$ converges to the heat-equation solution $\partial_t u = D\,\partial_x^2 u$.

## Depends on

- [One-dimensional run-and-tumble (telegrapher) process](one-dimensional-run-and-tumble-process.md)

## Proof depends on

- [One-dimensional run-and-tumble (telegrapher) process](one-dimensional-run-and-tumble-process.md)
- [Donsker's invariance principle](../../../central-limit-theorems/donsker-s-invariance-principle/donsker-invariance-principle.md)

## Sources

- M. Kac, *A stochastic model related to the telegrapher's equation*, Rocky Mountain J. Math. 4(3) (1974), 497–509, Sections 1–3, [Project Euclid](https://doi.org/10.1216/RMJ-1974-4-3-497).
- G. H. Weiss, *Some applications of persistent random walks and the telegrapher's equation*, Physica A 311(3–4) (2002), 381–410, Section 2, [DOI](https://doi.org/10.1016/S0378-4371(02)00805-1).
