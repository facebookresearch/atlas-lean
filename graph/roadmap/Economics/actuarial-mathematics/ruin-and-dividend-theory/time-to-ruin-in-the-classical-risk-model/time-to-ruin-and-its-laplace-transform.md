# Time to ruin and its Laplace transform

Consider the [classical risk process](../../lundberg-s-inequality-for-the-classical-risk-process.md) $U(t) = u + ct - \sum_{i=1}^{N(t)} X_i$ with initial surplus $u \ge 0$, premium rate $c$, Poisson claim counts of rate $\lambda > 0$ and i.i.d. claims $X_i$ independent of the counts. Suppose the claims have a density $p$ on $(0, \infty)$, with distribution function $P$, tail $\bar P = 1 - P$, finite mean $m_1$ and Laplace transform $\tilde p(s) = \int_0^\infty e^{-sx} p(x)\, dx$, and that $c = (1 + \theta)\lambda m_1$ with loading $\theta > 0$.

- The **time to ruin** is $T_u = \inf\{t \ge 0 : U(t) < 0\}$, with $T_u = \infty$ if $U(t) \ge 0$ for all $t$. The ultimate and finite-time ruin probabilities are $\psi(u) = \Pr(T_u < \infty)$ and $\psi(u, t) = \Pr(T_u \le t)$. When $t \mapsto \psi(u, t)$ has a density $w(u, \cdot)$ on $(0, \infty)$, it is the defective density of $T_u$; for $\psi(u) > 0$, $w_c(u, t) = w(u, t)/\psi(u)$ is the density of $T_u$ conditional on $T_u < \infty$.
- The **equilibrium distribution** of $P$ has density $p_1(x) = \bar P(x)/m_1$ on $(0, \infty)$ and Laplace transform $\tilde p_1$.
- For $\delta \ge 0$, the **Laplace transform of the time to ruin** is $\phi_\delta(u)$ $= \mathbb E\bigl[e^{-\delta T_u}\,\mathbf 1\{T_u < \infty\}\bigr]$, so that $\phi_0(u) = \psi(u)$.

## Depends on

- [Lundberg's inequality for the classical risk process](../../lundberg-s-inequality-for-the-classical-risk-process.md): the classical risk process.

## Proof depends on

This page gives a definition; there is no proof.

## Sources

- D. C. M. Dickson and G. E. Willmot, "The density of the time to ruin in the classical Poisson risk model", *ASTIN Bulletin* 35(1):45–60, 2005, <https://doi.org/10.2143/AST.35.1.583165>, Sections 1 and 2.
