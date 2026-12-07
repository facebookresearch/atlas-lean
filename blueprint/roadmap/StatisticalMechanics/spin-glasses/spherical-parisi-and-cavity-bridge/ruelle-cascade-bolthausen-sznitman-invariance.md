# Bolthausen–Sznitman invariance of Ruelle probability cascades

Exponentially reweighting a Ruelle probability cascade by i.i.d. hierarchical Gaussian variables along the tree leaves the cascade's joint law invariant and evaluates the log partition function recursively via the exact Parisi step.

Let $(v_\alpha)_{\alpha \in \mathbb{N}^r}$ be a Ruelle probability cascade with parameters $0 < \zeta_1 < \dots < \zeta_r < 1$. Let $(X_\alpha)_{\alpha \in \mathbb{N}^r}$ be a centered Gaussian process indexed by the leaves $\mathbb{N}^r$, independent of $(v_\alpha)$, constructed hierarchically as

$$
X_\alpha := \sum_{p = 1}^{r} a_p\, z_{(\alpha_1, \dots, \alpha_p)},
$$

where $(z_u)_{u \in \mathcal{T}_r \setminus \{\emptyset\}}$ are i.i.d. $\mathcal{N}(0, 1)$ random variables and $a_1, \dots, a_r \ge 0$ (so $\operatorname{Cov}(X_\alpha, X_\beta) = \sum_{p = 1}^{\alpha \wedge \beta} a_p^2$). More generally, let $(Y_\alpha)_{\alpha \in \mathbb{N}^r}$ be i.i.d. copies (independent of $(v_\alpha)$) of a real-valued random variable $Y$ satisfying $\mathbb{E}[e^{\zeta_r Y}] < \infty$.

**Theorem (Bolthausen–Sznitman invariance and recursive evaluation; Panchenko, 2013, Theorems 2.6 and 2.9).**

1. (Quasi-invariance under i.i.d. exponential tilt.) Define the tilted weights $\tilde{v}_\alpha := v_\alpha e^{Y_\alpha} / \sum_{\beta \in \mathbb{N}^r} v_\beta e^{Y_\beta}$. Then the tilted probability array $(\tilde{v}_\alpha)_{\alpha \in \mathbb{N}^r}$ has the exact same distribution (up to tree-automorphism reordering) as $(v_\alpha)_{\alpha \in \mathbb{N}^r}$, and its expected log-normalizer satisfies

$$
\mathbb{E}\biggl[\log \sum_{\alpha \in \mathbb{N}^r} v_\alpha\, e^{Y_\alpha}\biggr] = \frac{1}{\zeta_r} \log \mathbb{E}\bigl[e^{\zeta_r Y}\bigr].
$$

2. (Recursive evaluation of hierarchical Gaussian fields.) For any measurable function $f : \mathbb{R} \to \mathbb{R}$ with at most linear growth (e.g. $f(x) = \log \cosh(h + x)$), define recursively $X_r := f(X_\alpha)$ at level $r$ and, backward for $p = r, r - 1, \dots, 1$,

$$
X_{p - 1} := \frac{1}{\zeta_p} \log \mathbb{E}_{z_p}\bigl[\exp(\zeta_p X_p)\bigr],
$$

integrating over the level-$p$ standard Gaussian $z_p$. Then

$$
\mathbb{E}\biggl[\log \sum_{\alpha \in \mathbb{N}^r} v_\alpha\, \exp\bigl(f(X_\alpha)\bigr)\biggr] = X_0.
$$

In particular, for $f(x) = x$, $\mathbb{E}\bigl[\log \sum_\alpha v_\alpha e^{X_\alpha}\bigr] = \frac{1}{2}\sum_{p = 1}^{r} \zeta_p a_p^2$. This exact recursion converts Guerra's Gaussian interpolation and the Aizenman–Sims–Starr cavity step directly into the Parisi variational functional.

## Depends on

- [Ruelle probability cascades](ruelle-probability-cascades.md): Ruelle probability cascade $(v_\alpha)_{\alpha \in \mathbb{N}^r}$ and tree structure

## Proof depends on

- [Ruelle probability cascades](ruelle-probability-cascades.md): Poisson point process mapping theorem for intensity $\zeta_p x^{-1-\zeta_p}\, dx$ under multiplicative shifts $x \mapsto x e^Y$

## Background

- [The Parisi functional](../sherrington-kirkpatrick-model/parisi-functional.md): Parisi recursion emerging from backward integration over the cascade levels

## Sources

- D. Panchenko, *The Sherrington–Kirkpatrick Model*, Springer Monographs in Mathematics, Springer, 2013, Chapter 2, Theorems 2.6 and 2.9, [doi:10.1007/978-1-4614-6289-7](https://doi.org/10.1007/978-1-4614-6289-7).
- E. Bolthausen and A.-S. Sznitman, "On Ruelle's probability cascades and an abstract cavity method", *Communications in Mathematical Physics* 197 (1998), 247–276, Theorem 2.2, [doi:10.1007/s002200050450](https://doi.org/10.1007/s002200050450).
