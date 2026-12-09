# One-dimensional monotone rearrangement and quantile formula for $W_p$

On the real line $\mathbb{R}$, optimal transport for any convex cost $c(x, y) = h(|x - y|)$ is achieved by the comonotone coupling of quantile functions, giving the exact closed form $W_p^p(\mu, \nu) = \int_0^1 |F_\mu^{-1}(t) - F_\nu^{-1}(t)|^p\, dt$ and optimal Monge map $F_\nu^{-1} \circ F_\mu$ when $\mu$ is atomless.

**Theorem.** Let $\mu, \nu$ be Borel probability measures on $\mathbb{R}$ with cumulative distribution functions $F_\mu(x) := \mu((-\infty, x])$ and $F_\nu(y) := \nu((-\infty, y])$, and generalized inverses (quantile functions) $F_\mu^{-1}(t) := \inf\{x \in \mathbb{R} : F_\mu(x) \ge t\}$ for $t \in (0, 1)$. Let $h : [0, \infty) \to [0, \infty)$ be convex and nondecreasing with $h(0) = 0$, and set $c(x, y) := h(|x - y|)$.

1. **Comonotone optimal coupling:** The pushforward $\pi_{\mathrm{mon}} := (F_\mu^{-1}, F_\nu^{-1})_\# \mathcal{L}^1|_{(0,1)}$ is an optimal coupling of $\mu$ and $\nu$ for the cost $c$, giving

$$
\inf_{\pi \in \Pi(\mu, \nu)} \int_{\mathbb{R} \times \mathbb{R}} h(|x - y|)\, d\pi(x, y) = \int_0^1 h\bigl(|F_\mu^{-1}(t) - F_\nu^{-1}(t)|\bigr)\, dt.
$$

In particular, for every $p \in [1, \infty)$, $W_p^p(\mu, \nu) = \int_0^1 |F_\mu^{-1}(t) - F_\nu^{-1}(t)|^p\, dt$.
2. **Monotone Monge map:** If $\mu$ has no atoms, then the nondecreasing map $T_{\mathrm{mon}} := F_\nu^{-1} \circ F_\mu$ pushes $\mu$ forward to $\nu$ and solves Monge's problem with $(\mathrm{id}, T_{\mathrm{mon}})_\# \mu = \pi_{\mathrm{mon}}$ (uniquely if $h$ is strictly convex and the optimal cost is finite).

**Proof sketch.** By convexity of $h$, $c(x, y) = h(|x - y|)$ is submodular: $c(x_1, y_1) + c(x_2, y_2) \le c(x_1, y_2) + c(x_2, y_1)$ whenever $x_1 \le x_2$ and $y_1 \le y_2$. Every support point of $\pi_{\mathrm{mon}}$ is monotone ($x_1 < x_2 \implies y_1 \le y_2$), hence $c$-cyclically monotone (equivalently, $\pi_{\mathrm{mon}}$ maximizes $\pi((-\infty, x] \times (-\infty, y]) = \min(F_\mu(x), F_\nu(y))$ pointwise by the Hoeffding–Fréchet bound). When $\mu$ is atomless, $(F_\mu)_\# \mu = \mathcal{L}^1|_{(0,1)}$, so $(T_{\mathrm{mon}})_\# \mu = (F_\nu^{-1})_\# \mathcal{L}^1|_{(0,1)} = \nu$.

## Depends on

- [Monge's optimal transport problem and Kantorovich relaxation](monge-optimal-transport-problem.md)
- [Wasserstein distance of order $p$](../wasserstein-distances/wasserstein-distance/wasserstein.md)
- [Kantorovich duality attainment and $c$-cyclical monotonicity characterization](kantorovich-duality-attainment-and-cyclical-monotonicity.md)

## Proof depends on

- [Kantorovich duality attainment and $c$-cyclical monotonicity characterization](kantorovich-duality-attainment-and-cyclical-monotonicity.md)
- [Wasserstein distance of order $p$](../wasserstein-distances/wasserstein-distance/wasserstein.md)

## Sources

- C. Villani, [*Topics in Optimal Transportation*](https://doi.org/10.1090/gsm/058), Graduate Studies in Mathematics 58, AMS, 2003: Section 2.2, Theorem 2.18.
- F. Santambrogio, [*Optimal Transport for Applied Mathematicians*](https://doi.org/10.1007/978-3-319-20828-2), Birkhäuser, 2015: Section 2.2, Theorem 2.9 and Proposition 2.17.
