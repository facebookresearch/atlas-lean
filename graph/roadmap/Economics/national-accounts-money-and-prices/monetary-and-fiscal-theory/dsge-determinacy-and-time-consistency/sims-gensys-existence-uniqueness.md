# Sims existence and uniqueness for linear RE models

A singular linear rational expectations system has a stable solution for every shock exactly when the unstable block of the shock loading lies in the span of the unstable block of the expectational-error loading, and that solution is unique exactly when the stable block of errors is spanned by the unstable block.

**Setting.** Consider the [canonical singular system](singular-linear-re-system.md) $\Gamma_0y_t=\Gamma_1y_{t-1}+\Psi z_t+\Pi\eta_t$ with a regular pencil and no generalized eigenvalue of modulus exactly $1$. Let the QZ decomposition give unitary $Q,Z$ with $Q\Gamma_0Z=\Lambda$ and $Q\Gamma_1Z=\Omega$ upper triangular, ordered so that the stable eigenvalues come first, and split the rows of $Q$ as $Q_1$ (stable block) and $Q_2$ (unstable block). Shocks $z_t$ are martingale differences with uniformly bounded second moments. Fix a square-integrable initial state with $(Z^*y_0)^u=0$; the claim is structural, allowing full-rank fundamental innovations and nonzero martingale-difference innovations in the free error directions.

**Theorem (Sims 2002).**

1. A stable solution exists for every such shock process if and only if the column space of $Q_2\Psi$ is contained in the column space of $Q_2\Pi$.
2. Given existence, the stable solution is unique if and only if there is a matrix $\Phi$ with

    $$
    Q_1\Pi=\Phi\,Q_2\Pi ,
    $$

    that is, the row space of $Q_1\Pi$ lies in the row space of $Q_2\Pi$.

## Expansion

- Transform to $w_t=Z^{*}y_t$; the unstable block of $\Lambda w_t=\Omega w_{t-1}+Q\Psi z_t+Q\Pi\eta_t$ is stable only if $w^u_t=0$, forcing $Q_2\Psi z_t+Q_2\Pi\eta_t=0$.
- Solvability of this equation for $\eta_t$ for every $z_t$ is the column-space condition.
- The stable block is driven by $Q_1\Pi\eta_t$; it is pinned down by $z_t$ alone exactly when $Q_1\Pi$ vanishes on the kernel of $Q_2\Pi$, which is the row-space condition.

## Depends on

- [Singular linear rational expectations system](singular-linear-re-system.md)

## Proof depends on

- [Blanchard-Kahn determinacy theorem](../../../macroeconomic-models/dynamic-and-stochastic-macroeconomics/new-keynesian-dsge-and-determinacy/blanchard-kahn-determinacy-theorem.md)

## Sources

- Christopher A. Sims, Solving linear rational expectations models, Computational Economics 20(1-2), 1-20, 2002: [doi:10.1023/a:1020517101123](https://doi.org/10.1023/a:1020517101123)
