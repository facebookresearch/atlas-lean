# Moments of the two-state symmetric process

This page records the covariance of the leaf values and the conditional variance of the two-state symmetric Markov process on a phylogenetic tree. This simplest discrete model of sequence evolution underlies the information geometry of wald space.

Let $T$ be a phylogenetic tree with edge lengths and $\ell_{t_1 t_2}$ the path length between points $t_1, t_2$ of $T$. The two-state symmetric Markov process assigns $X(t) \in \{0, 1\}$ to each point, is stationary with $X(t) \sim \mathrm{Bern}(1/2)$ (Bernoulli with success probability $1/2$), and has

$$\Pr\bigl(X(t_2) = X(t_1)\bigr) = \tfrac{1}{2}\bigl(1 + e^{-\ell_{t_1 t_2}}\bigr), \qquad \Pr\bigl(X(t_2) \ne X(t_1)\bigr) = \tfrac{1}{2}\bigl(1 - e^{-\ell_{t_1 t_2}}\bigr).$$

For a leaf $u$ of $T$ write $X_u = X(u)$ for its value, and $\ell_{uv}$ for the path length between leaves $u, v$.

**Lemma.** For leaves $u, v$ with values $X_u, X_v$, $\operatorname{Cov}(X_u, X_v) = \tfrac{1}{4} e^{-\ell_{uv}}$, and for points $t_1, t_2$ of $T$ the conditional law of $X(t_2)$ given $X(t_1) = \omega \in \{0, 1\}$ has variance $\tfrac{1}{4}\bigl(1 - e^{-2\ell_{t_1 t_2}}\bigr)$.

## Depends on

None.

## Proof depends on

None.

## Expansion

$\operatorname{Cov}(X_u, X_v) = \Pr(X_u = X_v = 1) - \tfrac14 = \tfrac12 \cdot \tfrac12(1 + e^{-\ell_{uv}}) - \tfrac14$. Given $X(t_1) = \omega$, $X(t_2)$ is Bernoulli with success probability $\tfrac12(1 \pm e^{-\ell})$, whose variance is $\tfrac14(1 - e^{-2\ell})$. Equivalently, the parity of $X$ flips at the events of a Poisson process of rate $1/2$ per unit of edge length, since a Poisson count of rate $r$ over length $\ell$ is even with probability $\tfrac12(1 + e^{-2r\ell})$. The source's simulation remark says rate one, which would give $e^{-2\ell}$ in place of $e^{-\ell}$; this page follows the transition law (2.1).

## Sources

- M. K. Garba et al., *Information geometry for phylogenetic trees*, J. Math. Biol. 82 (2021), 19. <https://doi.org/10.1007/s00285-021-01553-x> (PMCID: PMC7884381) Section 2.3, Lemma 2.1.
