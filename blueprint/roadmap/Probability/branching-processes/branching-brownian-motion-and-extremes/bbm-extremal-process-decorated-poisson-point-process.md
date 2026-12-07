# Extremal process of branching Brownian motion as a decorated Poisson point process

The entire extremal point process $\mathcal{E}_t = \sum_{u \in \mathcal{N}(t)} \delta_{X_u(t) - m(t)}$ of branching Brownian motion converges weakly to a randomly shifted decorated Poisson point process driven by the derivative martingale $Z_{\infty}$.

Let $\mathcal{E}_t = \sum_{u \in \mathcal{N}(t)} \delta_{X_u(t) - m(t)}$ be the point process of particle positions of standard 1D binary branching Brownian motion recentered by $m(t) = \sqrt{2}\,t - \frac{3}{2\sqrt{2}}\ln t$. Then as $t \to \infty$, $\mathcal{E}_t$ converges weakly (in the vague topology on locally finite Radon measures on $\mathbb{R}$) to a **randomly shifted decorated Poisson point process** (DPPP)

$$
\mathcal{E} = \sum_{i \ge 1} \sum_{j \ge 1} \delta_{p_i + \Delta_{i, j}}.
$$

**Cluster leaders.** Conditionally on $Z_{\infty}$, $(p_i)_{i \ge 1}$ are the atoms of a Poisson random measure on $\mathbb{R}$ with $\sigma$-finite random intensity measure $C Z_{\infty} \sqrt{2}\,e^{-\sqrt{2}\,x}\,dx$.

**Independent decorations.** Independently of $(p_i)$ and $Z_{\infty}$, the decoration point processes $\mathcal{D}_i = \sum_{j \ge 1} \delta_{\Delta_{i, j}}$ are i.i.d. copies of a universal cluster law $\mathcal{D}$ supported on $(-\infty, 0]$ with an atom at $0$, encoding the genealogical relatives that branched off a cluster leader in the final $O(1)$ units of time.

## Depends on

- [Lalley–Sellke derivative martingale convergence and randomly shifted Gumbel limit](lalley-sellke-randomly-shifted-gumbel-limit.md)
- [Poisson random measure with σ-finite intensity](../../infinite-divisibility-regular-variation/levy-processes-and-functional-limits/poisson-random-measure-with-sigma-finite-intensity.md)

## Proof depends on

- [Lalley–Sellke derivative martingale convergence and randomly shifted Gumbel limit](lalley-sellke-randomly-shifted-gumbel-limit.md)
- [Bramson's logarithmic shift for the maximum of branching Brownian motion](bramson-logarithmic-shift-of-bbm-maximum.md)
- [Poisson random measure with σ-finite intensity](../../infinite-divisibility-regular-variation/levy-processes-and-functional-limits/poisson-random-measure-with-sigma-finite-intensity.md)

## Expansion

Break this frontier theorem into components following Arguin–Bovier–Kistler (2013) and Aïdékon–Berestycki–Brunet–Shi (2013):

1. Genealogy localization of extremal particles: any two particles within $O(1)$ of $m(t)$ at time $t$ split either within $[0, r]$ or within $[t - r, t]$ with probability tending to $1$ as $r \to \infty$.
2. Convergence of the thinned process of cluster maxima (auxiliary extremal process $\tilde{\mathcal{E}}_t$) to the Cox/Poisson random measure with random intensity $C Z_{\infty} \sqrt{2}\,e^{-\sqrt{2}\,x}\,dx$ via Laplace functionals and generalized FKPP equations.
3. Construction and well-definedness of the universal decoration law $\mathcal{D}$ as the $t \to \infty$ conditional law of $\sum_{u \in \mathcal{N}(t)} \delta_{X_u(t) - M_t}$ given $M_t \ge \sqrt{2}\,t$.
4. Superposition assembly proving vague convergence $\mathcal{E}_t \Rightarrow \sum_i \sum_j \delta_{p_i + \Delta_{i,j}}$.

## Sources

- L.-P. Arguin, A. Bovier, and N. Kistler, *The extremal process of branching Brownian motion*, Probab. Theory Relat. Fields 157 (2013), 535–574, Theorem 2.1, [Springer](https://doi.org/10.1007/s00440-012-0464-x).
- E. Aïdékon, J. Berestycki, É. Brunet, and Z. Shi, *Branching Brownian motion seen from its tip*, Probab. Theory Relat. Fields 157 (2013), 405–451, Theorem 1.1, [Springer](https://doi.org/10.1007/s00440-012-0461-0).
- A. Bovier, *Gaussian Processes on Trees*, Cambridge University Press (2017), [Cambridge University Press](https://doi.org/10.1017/9781316675779).
