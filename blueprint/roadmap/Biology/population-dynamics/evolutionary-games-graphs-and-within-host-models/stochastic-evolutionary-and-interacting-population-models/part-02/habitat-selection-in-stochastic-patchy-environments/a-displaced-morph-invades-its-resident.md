# A displaced morph invades its resident

Two morphs of one species live in a stochastic patchy environment and differ only in how they split their time among the patches. This page asks whether a morph that cannot invade a persisting resident morph can itself be invaded by that resident.

A population lives in $n$ patches. Patch $i$ has intrinsic growth rate $\mu_i$ and strength of intraspecific competition $\kappa_i > 0$, and the patch noise is a Brownian motion with covariance matrix $\Sigma = (\sigma_{ij})$. Write $\mu = (\mu_1,\dots,\mu_n)$ and $x\cdot y = \sum_i x_i y_i$ for the Euclidean inner product. A **patch-selection strategy** is a probability vector $\alpha \in \Delta_n$, the fraction of time spent in each patch, where $\Delta_n = \{\alpha \in [0,\infty)^n : \sum_i \alpha_i = 1\}$. Write $\langle \alpha,\beta\rangle_\kappa = \sum_i \kappa_i\alpha_i\beta_i$. Alone, a morph with strategy $\alpha$ is a stochastic logistic diffusion that persists with a Gamma stationary law iff $\alpha\cdot(\mu - \Sigma\alpha/2) > 0$.

**Invasion rate.** For strategies $\alpha, \beta \in \Delta_n$, the invasion rate of a rare $\beta$-morph into a resident $\alpha$-morph is

$$
\mathcal I(\alpha,\beta) = \beta\cdot\Big(\mu - \frac{\Sigma\beta}{2}\Big) - \frac{\langle\alpha,\beta\rangle_\kappa}{\langle\alpha,\alpha\rangle_\kappa}\;\alpha\cdot\Big(\mu - \frac{\Sigma\alpha}{2}\Big)
$$

if $\alpha\cdot(\mu - \Sigma\alpha/2) > 0$, and $\mathcal I(\alpha,\beta) = \beta\cdot(\mu - \Sigma\beta/2)$ if $\alpha\cdot(\mu - \Sigma\alpha/2) \le 0$, when the resident goes extinct. $\mathcal I(\beta,\alpha)$ is the same quantity with the roles of $\alpha$ and $\beta$ exchanged.

**Theorem.** If $\alpha\cdot(\mu - \Sigma\alpha/2) > 0$ and $\mathcal I(\alpha,\beta) < 0$, then $\mathcal I(\beta,\alpha) > 0$.

## Expansion

Write $A = \alpha\cdot(\mu - \Sigma\alpha/2)$ and $B = \beta\cdot(\mu - \Sigma\beta/2)$. If $B \le 0$, then $\mathcal I(\beta,\alpha) = A > 0$. If $B > 0$, then $\mathcal I(\alpha,\beta) = B - A\langle\alpha,\beta\rangle_\kappa/\langle\alpha,\alpha\rangle_\kappa$ and $\mathcal I(\beta,\alpha) = A - B\langle\alpha,\beta\rangle_\kappa/\langle\beta,\beta\rangle_\kappa$. If $\mathcal I(\beta,\alpha)$ were nonpositive, the Cauchy–Schwarz inequality $\langle\alpha,\beta\rangle_\kappa \le \langle\alpha,\alpha\rangle_\kappa^{1/2}\langle\beta,\beta\rangle_\kappa^{1/2}$ would give both $B\langle\alpha,\alpha\rangle_\kappa^{1/2} \ge A\langle\beta,\beta\rangle_\kappa^{1/2}$ and $B\langle\alpha,\alpha\rangle_\kappa^{1/2} < A\langle\beta,\beta\rangle_\kappa^{1/2}$.

## Remarks

- "The invasion rate satisfies I(α, β) ≤ β · (µ − Σβ/2)." (Section 3, Corollary 3.3)

## Depends on

None.

## Sources

- Steven N. Evans, Alexandru Hening, Sebastian J. Schreiber, "Protected polymorphisms and evolutionary stability of patch-selection strategies in stochastic environments", arXiv (2014); Journal of Mathematical Biology (2015). Section 3 (Proposition 3.1, the invasion rate, and Proposition 3.2). <https://doi.org/10.48550/arXiv.1404.6759>. Published version: Journal of Mathematical Biology 71(2) (2015), 325–359, <https://doi.org/10.1007/s00285-014-0824-5>; locators above refer to the arXiv version.
