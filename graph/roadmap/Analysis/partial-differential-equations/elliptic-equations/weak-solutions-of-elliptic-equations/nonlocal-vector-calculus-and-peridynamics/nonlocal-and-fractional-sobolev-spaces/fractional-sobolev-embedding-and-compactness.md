# Fractional Sobolev embeddings and Rellich–Kondrachov compactness

Fractional Sobolev spaces $W^{s,p}(\Omega)$ satisfy the fractional Sobolev embedding into $L^{p_s^*}$ for $sp < d$, Morrey–Hölder embedding into $C^{0, s - d/p}$ for $sp > d$, and compact embedding into $L^q(\Omega)$ for $1 \le q < p_s^*$ on bounded extension domains.

Let $d \ge 1$, $s \in (0, 1)$, and $p \in [1, \infty)$. Let $\Omega \subseteq \mathbb{R}^d$ be an open $W^{s,p}$-extension domain, meaning it admits a bounded linear extension operator from $W^{s,p}(\Omega)$ to $W^{s,p}(\mathbb{R}^d)$ (for instance, $\Omega = \mathbb{R}^d$ or any bounded open set with Lipschitz boundary).

**(1) Subcritical regime ($sp < d$).** Set the fractional critical Sobolev exponent

$$
p_s^* = \frac{dp}{d - sp} > p.
$$

There exists $C = C(d, p, s, \Omega) > 0$ such that $W^{s,p}(\Omega) \hookrightarrow L^q(\Omega)$ continuously for every $q \in [p, p_s^*]$. For $\Omega = \mathbb{R}^d$, the homogeneous estimate $\|u\|_{L^{p_s^*}} \le C(d, p, s)\,[u]_{W^{s,p}}$ holds for every measurable, compactly supported $u : \mathbb{R}^d \to \mathbb{R}$.

**(2) Borderline regime ($sp = d$).** For every finite $q \in [p, \infty)$, $W^{s,p}(\Omega) \hookrightarrow L^q(\Omega)$ continuously.

**(3) Supercritical regime ($sp > d$).** Suppose in addition that $\Omega$ has no external cusps (for instance, $\Omega = \mathbb{R}^d$ or a bounded Lipschitz domain), and set $\alpha = s - d/p \in (0, 1)$. Every $u \in W^{s,p}(\Omega)$ admits a representative in $C^{0,\alpha}(\overline{\Omega})$ satisfying

$$
\|u\|_{C^{0,\alpha}(\overline{\Omega})} \le C(d, p, s, \Omega) \,\|u\|_{W^{s,p}(\Omega)}.
$$

**(4) Fractional Rellich–Kondrachov compactness.** If $\Omega \subset \mathbb{R}^d$ is a bounded open $W^{s,p}$-extension domain, then every bounded sequence in $W^{s,p}(\Omega)$ has a subsequence converging strongly in $L^q(\Omega)$ for every $q \in [1, p_s^*)$ when $sp < d$ (and for every $q \in [1, p]$ when $sp \ge d$).

## Depends on

- [Fractional Sobolev–Slobodeckij spaces](fractional-sobolev-slobodeckij-spaces.md)

## Proof depends on

- [Fractional Sobolev–Slobodeckij spaces](fractional-sobolev-slobodeckij-spaces.md)
- [Rellich–Kondrachov, compactness form](../../../../../function-spaces/rellich-kondrachov-theorem/is-compact-rellich-ball.md)

## Sources

- [E. Di Nezza, G. Palatucci and E. Valdinoci, *Hitchhiker's guide to the fractional Sobolev spaces*, Bull. Sci. Math. 136(5) (2012), 521–573](https://doi.org/10.1016/j.bulsci.2011.12.004), Theorems 6.5, 6.7, 6.10, 7.1, Corollary 7.2, and Theorem 8.2.
