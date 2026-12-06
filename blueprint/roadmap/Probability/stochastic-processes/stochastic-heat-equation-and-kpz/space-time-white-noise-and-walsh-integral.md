# Space-time white noise and the Walsh stochastic integral

Gaussian space-time white noise $\xi$ on $[0, \infty) \times \mathbb{R}$ is an isonormal Gaussian family indexed by $L^2([0, \infty) \times \mathbb{R})$, defining the Walsh integral $\int_0^t \int_{\mathbb{R}} H(s, y)\,\xi(ds, dy)$ with $L^2$ isometry.

Let $(\Omega, \mathcal{F}, (\mathcal{F}_t)_{t \ge 0}, \mathbb{P})$ be a filtered probability space satisfying the usual conditions. **Gaussian space-time white noise** $\xi$ on $[0, \infty) \times \mathbb{R}$ is an orthogonal martingale measure indexed by finite-measure Borel sets $A \subset [0, \infty) \times \mathbb{R}$ such that:

1. each $\xi(A)$ is centered Gaussian with $\mathbb{E}[\xi(A)\xi(B)] = |A \cap B|$ (two-dimensional Lebesgue measure);
2. for every $t \ge 0$ and Borel $A \subset [0, t] \times \mathbb{R}$ of finite measure, $\xi(A)$ is $\mathcal{F}_t$-measurable, while $\xi(B)$ is independent of $\mathcal{F}_t$ whenever $B \subset (t, \infty) \times \mathbb{R}$.

For any predictable random field $H : [0, T] \times \mathbb{R} \times \Omega \to \mathbb{R}$ satisfying $\mathbb{E}[\int_0^T \int_{\mathbb{R}} H(s, y)^2\, dy\, ds] < \infty$, the **Walsh stochastic integral** $M_t = \int_0^t \int_{\mathbb{R}} H(s, y)\, \xi(ds, dy)$ is the unique $L^2$-extension from elementary predictable fields, forming a continuous square-integrable $(\mathcal{F}_t)$-martingale satisfying the **Walsh isometry**

$$
\mathbb{E}\left[\left(\int_0^t \int_{\mathbb{R}} H(s, y)\, \xi(ds, dy)\right)^2\right] = \mathbb{E}\left[\int_0^t \int_{\mathbb{R}} H(s, y)^2\, dy\, ds\right].
$$

## Depends on

- [Existence of Brownian motion](../../stochastic-calculus/construction-and-sample-paths-of-brownian-motion/exists-is-brownian-real.md)
- [Itô integral as an element of $L^2$](../../stochastic-calculus/it-integral/ito-integral-l2.md)

## Proof depends on

- [Existence of Brownian motion](../../stochastic-calculus/construction-and-sample-paths-of-brownian-motion/exists-is-brownian-real.md)
- [Itô integral as an element of $L^2$](../../stochastic-calculus/it-integral/ito-integral-l2.md)

## Sources

- J. B. Walsh, *An introduction to stochastic partial differential equations*, in *École d'Été de Probabilités de Saint-Flour XIV—1984*, Lecture Notes in Math. 1180, Springer (1986), 265–439, [Springer](https://doi.org/10.1007/BFb0074920), Chapter 2, Theorem 2.5 (pp. 291–302).
- D. Khoshnevisan, *Analysis of Stochastic Partial Differential Equations*, CBMS Regional Conference Series in Mathematics 119, American Mathematical Society (2014), [AMS](https://doi.org/10.1090/cbms/119), Chapter 3, Section 3.2.
