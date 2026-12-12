# Separating and pooling equilibria in the Spence signaling game

In the two-type Spence signaling game with strict single-crossing, both a continuum of separating perfect Bayesian equilibria and a continuum of pooling perfect Bayesian equilibria exist under pessimistic off-path beliefs.

Consider a [Spence job-market signaling game](spence-job-market-signaling-game.md) with $\theta_L < \theta_H$, prior $p \in (0, 1)$, and mean productivity $\bar{\theta} = p \theta_H + (1 - p) \theta_L$. Because $c(\cdot, \theta)$ is continuous, strictly increasing from $0$ to $\infty$, and satisfies $c(e, \theta_H) < c(e, \theta_L)$ for $e > 0$, there exist unique thresholds $0 < \underline{e} < \bar{e}$ and $\hat{e}_p > 0$ solving

$$
c(\underline{e}, \theta_L) = \theta_H - \theta_L, \qquad c(\bar{e}, \theta_H) = \theta_H - \theta_L, \qquad c(\hat{e}_p, \theta_L) = \bar{\theta} - \theta_L.
$$

**Theorem (Spence 1973; Mas-Colell–Whinston–Green Section 13.C).**

1. **Separating PBE:** A pair $(e_L, e_H)$ with $e_L \neq e_H$ is the outcome of a separating [PBE](perfect-bayesian-equilibrium-of-signaling-game.md) if and only if $e_L = 0$ and $e_H \in [\underline{e}, \bar{e}]$, with equilibrium wages $w^*(0) = \theta_L$ and $w^*(e_H) = \theta_H$.
2. **Pooling PBE:** A common education level $e_p \ge 0$ is the outcome of a pooling PBE if and only if $e_p \in [0, \hat{e}_p]$, with equilibrium wage $w^*(e_p) = \bar{\theta}$.

**Proof sketch.** In any separating PBE, type $\theta_L$ earns at least $\theta_L$ at $e = 0$ since $w^*(0) \ge \theta_L$, forcing $e_L = 0$; no-imitation by $\theta_L$ requires $\theta_H - c(e_H, \theta_L) \le \theta_L$ ($e_H \ge \underline{e}$), while non-deviation of $\theta_H$ to $0$ requires $\theta_H - c(e_H, \theta_H) \ge \theta_L$ ($e_H \le \bar{e}$). Setting off-path beliefs $\mu(e) = 0$ for $e \neq e_H$ supports every $e_H \in [\underline{e}, \bar{e}]$. In any pooling PBE at $e_p$, type $\theta_L$ prefers $e_p$ to $0$ iff $\bar{\theta} - c(e_p, \theta_L) \ge \theta_L$ (which implies $\theta_H$ also prefers $e_p$ to $0$), and off-path beliefs $\mu(e) = 0$ for $e \neq e_p$ support every $e_p \in [0, \hat{e}_p]$.

## Depends on

- [Spence job-market signaling game](spence-job-market-signaling-game.md)
- [Perfect Bayesian equilibrium of the two-type Spence signaling game](perfect-bayesian-equilibrium-of-signaling-game.md)

## Proof depends on

- [Spence job-market signaling game](spence-job-market-signaling-game.md)
- [Perfect Bayesian equilibrium of the two-type Spence signaling game](perfect-bayesian-equilibrium-of-signaling-game.md)

## Sources

- Andreu Mas-Colell, Michael D. Whinston, and Jerry R. Green, *Microeconomic Theory*, Oxford University Press, 1995, ISBN 978-0-19-507340-9, Section 13.C (pp. 453–458).
- Michael Spence, "Job Market Signaling", *The Quarterly Journal of Economics* 87(3):355–374, 1973, [doi:10.2307/1882010](https://doi.org/10.2307/1882010), Section 5 ("Properties of informational equilibria: an example", pp. 361–368).
- Joel Sobel, "Signaling Games", *Encyclopedia of Complexity and Systems Science*, Springer, 2009, [doi:10.1007/978-0-387-30440-3_481](https://doi.org/10.1007/978-0-387-30440-3_481), "Separating Equilibrium" and "Multiple Equilibria and Selection" (pp. 8128–8130).
