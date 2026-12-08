# Monge's optimal transport problem and Kantorovich relaxation

Monge's problem minimizes the expected transport cost $\int_X c(x, T(x))\, d\mu(x)$ over measurable pushforward maps $T_\# \mu = \nu$; every transport map induces a graph coupling $(\mathrm{id}, T)_\# \mu$, embedding Monge's problem inside Kantorovich's linear relaxation, where minimizers always exist even when mass must split.

Let $(X, \mathcal{A}, \mu)$ and $(Y, \mathcal{B}, \nu)$ be probability spaces (typically Polish spaces with their Borel $\sigma$-algebras) and let $c : X \times Y \to [0, \infty]$ be a measurable cost function. A measurable map $T : X \to Y$ is a **transport map** from $\mu$ to $\nu$ if the pushforward measure satisfies $T_\# \mu = \nu$, that is, $\mu(T^{-1}(B)) = \nu(B)$ for all $B \in \mathcal{B}$. **Monge's optimal transport problem** seeks

$$
\inf \left\{ \int_X c\bigl(x, T(x)\bigr)\, d\mu(x) : T : X \to Y \text{ measurable},\ T_\# \mu = \nu \right\}.
$$

Every transport map $T$ determines a deterministic coupling $\pi_T := (\mathrm{id}_X, T)_\# \mu \in \Pi(\mu, \nu)$ whose Kantorovich cost equals $\int_X c(x, T(x))\, d\mu(x)$, so the Kantorovich infimum is always less than or equal to the Monge infimum. Unlike Kantorovich's problem, Monge's feasible set can be empty (for example, when $\mu = \delta_0$ and $\nu = \frac{1}{2}\delta_{-1} + \frac{1}{2}\delta_1$, no map can split a Dirac atom) or fail to attain its infimum even when feasible maps exist.

## Depends on

- [Couplings](../monge-kantorovich-existence-theorem/couplings.md)
- [Kantorovich cost](../monge-kantorovich-existence-theorem/kantorovich-cost.md)

## Proof depends on

- [Couplings](../monge-kantorovich-existence-theorem/couplings.md)
- [Kantorovich cost](../monge-kantorovich-existence-theorem/kantorovich-cost.md)

## Sources

- C. Villani, [*Optimal Transport: Old and New*](https://doi.org/10.1007/978-3-540-71050-9), Grundlehren der mathematischen Wissenschaften 338, Springer, 2009: Introduction and Chapter 1 (pp. 3–10).
- F. Santambrogio, [*Optimal Transport for Applied Mathematicians*](https://doi.org/10.1007/978-3-319-20828-2), Birkhäuser, 2015: Section 1.1.
