# Order statistics and gap scaling for symmetric stable Lévy flights

For symmetric $\mu$-stable Lévy flights ($0 < \mu < 2$) with power-law jump density tails, the first gap $d_{1,n}$ converges in distribution for every $\mu \in (0, 2)$ to a stationary law with survival tail $\delta^{-\mu}$, whose mean is finite for $1 < \mu < 2$ and infinite for $0 < \mu \le 1$.

Let $(X_j)_{j \ge 1}$ be i.i.d. continuous symmetric real random variables with density $f$ satisfying the regularly varying tail asymptotic $f(x) \sim A |x|^{-1 - \mu}$ as $|x| \to \infty$ (and hence $1 - \hat{f}(k) \sim (a|k|)^\mu$ as $k \to 0$) for stability index $\mu \in (0, 2)$ and positive constants $A, a > 0$. Let $d_{1,n} = M_{1,n} - M_{2,n}$ be the first gap of the $n$-step trajectory.

**Stationary heavy-tailed limit for all $\mu \in (0, 2)$.** Because the Pollaczek–Spitzer renewal function grows as $U_\mu(y) \sim \frac{y^{\mu/2}}{a^{\mu/2}\,\Gamma(1 + \mu/2)}$ as $y \to \infty$, the product $f(y) U_\mu(y) = O(y^{-1 - \mu/2})$ is integrable on $(0, \infty)$ for every $\mu \in (0, 2)$, with normalization $\int_0^{\infty} f(y) U_\mu(y)\,dy = 1$. Consequently, for every $\mu \in (0, 2)$, $d_{1,n}$ converges in distribution as $n \to \infty$ to a proper stationary law $d_1^{\infty}$ satisfying

$$
\mathbb{P}(d_1^{\infty} > \delta) = \left(\int_0^{\infty} f(\delta + y)\,U_\mu(y)\,dy\right)^2 \sim c_\mu^2\,\delta^{-\mu} \qquad (\delta \to \infty)
$$

for an explicit positive constant $c_\mu > 0$.

**Finite-versus-infinite mean gap transition at $\mu = 1$.** Since $\mathbb{P}(d_1^{\infty} > \delta) \sim c_\mu^2 \delta^{-\mu}$, the stationary mean gap $\mathbb{E}[d_1^{\infty}]$ is finite if $1 < \mu < 2$ and diverges to $+\infty$ if $0 < \mu \le 1$ (and indeed $\mathbb{E}[d_{1,n}] = +\infty$ for every $n \ge 1$ when $0 < \mu \le 1$, since $\mathbb{P}(d_{1,n} > \delta)$ inherits the $\delta^{-\mu}$ jump tail).

## Depends on

- [Order statistics and gaps of a one-dimensional random walk](order-statistics-and-gaps-of-random-walks.md)
- [Exact generating function of the first gap of a symmetric random walk](exact-first-gap-distribution-of-symmetric-walk.md)
- [Stable distribution of a given index](../../../infinite-divisibility-regular-variation/stable-distributions-and-domains-of-attraction/is-stable.md)

## Proof depends on

- [Exact generating function of the first gap of a symmetric random walk](exact-first-gap-distribution-of-symmetric-walk.md)
- [Pollaczek–Spitzer formula for continuous symmetric random walks](../fluctuation-theory-and-sparre-andersen/pollaczek-spitzer-formula.md)
- [Stable distribution of a given index](../../../infinite-divisibility-regular-variation/stable-distributions-and-domains-of-attraction/is-stable.md)

## Expansion

Break this umbrella theorem into sub-results following Majumdar–Mounaix–Schehr (2013) and Schehr–Majumdar (2012, 2014):

1. Asymptotic growth $U_\mu(y) \sim \frac{y^{\mu/2}}{a^{\mu/2}\,\Gamma(1 + \mu/2)}$ of the Pollaczek–Spitzer renewal function via Karamata's Tauberian theorem applied to the small-$\lambda$ limit of the Pollaczek–Spitzer integral.
2. Exact tail evaluation of $c(\delta) = \int_0^{\infty} f(\delta + y) U_\mu(y)\,dy$, proving $c(\delta) \sim c_\mu \delta^{-\mu/2}$, properness $c(0) = 1$, and $\mathbb{P}(d_1^{\infty} > \delta) \sim c_\mu^2 \delta^{-\mu}$ for all $\mu \in (0, 2)$.
3. Convergence $\mathbb{E}[d_{1,n}] \to \mathbb{E}[d_1^{\infty}] < \infty$ when $1 < \mu < 2$, versus $\mathbb{E}[d_{1,n}] = +\infty$ for every $n \ge 1$ when $0 < \mu \le 1$.

## Sources

- S. N. Majumdar, P. Mounaix, and G. Schehr, *Exact statistics of the gap and time interval between the first two maxima of random walks and Lévy flights*, Phys. Rev. Lett. 111 (2013), 070601, [APS](https://doi.org/10.1103/PhysRevLett.111.070601).
- G. Schehr and S. N. Majumdar, *Universal order statistics of random walks*, Phys. Rev. Lett. 108 (2012), 040601, [APS](https://doi.org/10.1103/PhysRevLett.108.040601).
- G. Schehr and S. N. Majumdar, *Exact record and order statistics of random walks via first-passage ideas*, in *First-Passage Phenomena and Their Applications* (R. Metzler, G. Oshanin, S. Redner, eds.), World Scientific (2014), Chapter 10, [World Scientific](https://doi.org/10.1142/9789814590297_0010).
- S. N. Majumdar, A. Pal, and G. Schehr, *Extreme value statistics of correlated random variables: a pedagogical review*, Phys. Rep. 840 (2020), 1–32, [DOI](https://doi.org/10.1016/j.physrep.2019.10.005).
