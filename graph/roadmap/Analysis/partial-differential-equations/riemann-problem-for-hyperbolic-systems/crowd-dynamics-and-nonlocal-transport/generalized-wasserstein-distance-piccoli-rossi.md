# Piccoli–Rossi generalized Wasserstein distance for measures with unequal mass

The Piccoli–Rossi generalized Wasserstein distance $W_p^{a,b}$ compares finite nonnegative Borel measures on $\mathbb{R}^d$ of possibly different total mass: mass may be removed at cost $a$ per unit, and the equal-mass parts that remain are compared by $b$ times a Wasserstein transport cost.

Let $d \ge 1$, $p \in [1, \infty)$ and $a, b \in (0, \infty)$. Let $\mathcal{M}$ be the space of finite nonnegative Borel measures on $\mathbb{R}^d$, and write $|\mu| = \mu(\mathbb{R}^d)$ for the mass of $\mu \in \mathcal{M}$; for a signed Borel measure $\mu = \mu^+ - \mu^-$ write $|\mu| = |\mu^+| + |\mu^-|$, so that $|\mu - \tilde{\mu}|$ is the total variation distance. Let $\mathcal{M}^p \subset \mathcal{M}$ be the measures with finite $p$-th moment, $\int_{\mathbb{R}^d} |x|^p \, d\mu(x) < \infty$.

For $\tilde{\mu}, \tilde{\nu} \in \mathcal{M}^p$ of equal mass $m = |\tilde{\mu}| = |\tilde{\nu}|$, the transport term is the unnormalized Wasserstein distance

$$
W_p(\tilde{\mu}, \tilde{\nu}) = m^{1/p}\, W_p\bigl(\tilde{\mu}/m, \tilde{\nu}/m\bigr) \quad (m > 0), \qquad W_p(0, 0) = 0,
$$

where on the right $W_p$ is the Wasserstein distance of order $p$ between probability measures; equivalently $W_p(\tilde{\mu}, \tilde{\nu}) = \bigl(|\tilde{\mu}| \min_{\pi} \int |x - y|^p \, d\pi(x, y)\bigr)^{1/p}$, the minimum over probability measures $\pi$ on $\mathbb{R}^d \times \mathbb{R}^d$ with marginals $\tilde{\mu}/m$ and $\tilde{\nu}/m$, and $W_p(k\tilde{\mu}, k\tilde{\nu}) = k^{1/p} W_p(\tilde{\mu}, \tilde{\nu})$ for $k \ge 0$.

The **generalized Wasserstein distance** of $\mu, \nu \in \mathcal{M}$ is

$$
W_p^{a,b}(\mu, \nu) = \inf \Bigl\{ a\,|\mu - \tilde{\mu}| + a\,|\nu - \tilde{\nu}| + b\, W_p(\tilde{\mu}, \tilde{\nu}) \;:\; \tilde{\mu}, \tilde{\nu} \in \mathcal{M}^p,\ |\tilde{\mu}| = |\tilde{\nu}| \Bigr\}.
$$

Only the intermediate measures $\tilde{\mu}, \tilde{\nu}$ are required to have finite $p$-th moment; $\mu$ and $\nu$ are arbitrary finite measures. For $p = 1$ this coincides with the distance $W_1^{a,b}$ of Piccoli and Rossi's 2016 paper, whose Definition 3 takes the $p$-th root of $a^p(|\mu - \tilde{\mu}| + |\nu - \tilde{\nu}|)^p + b^p W_p^p(\tilde{\mu}, \tilde{\nu})$ with the mass factor $|\tilde{\mu}|$ in place of $|\tilde{\mu}|^{1/p}$ (its footnotes 1 and 3 compare the two definitions).

## Depends on

- [Wasserstein distance of order $p$](../../../../MeasureTheory/optimal-transport/wasserstein-distances/wasserstein-distance/wasserstein.md)

## Proof depends on

- [Wasserstein distance of order $p$](../../../../MeasureTheory/optimal-transport/wasserstein-distances/wasserstein-distance/wasserstein.md)

## Sources

- [B. Piccoli and F. Rossi, Generalized Wasserstein distance and its application to transport equations with source, *Arch. Ration. Mech. Anal.* 211 (2014), 335–358](https://doi.org/10.1007/s00205-013-0669-x), Sections 1.1–1.2, eq. (3) and Definition 1 (Definition 4 in arXiv:1206.3219v1).
- [B. Piccoli and F. Rossi, On properties of the generalized Wasserstein distance, *Arch. Ration. Mech. Anal.* 222 (2016), 1339–1365](https://doi.org/10.1007/s00205-016-1026-7), Sections 2.1–2.2, Definition 3 and footnotes 1 and 3 (numbering of arXiv:1304.7014v3).
