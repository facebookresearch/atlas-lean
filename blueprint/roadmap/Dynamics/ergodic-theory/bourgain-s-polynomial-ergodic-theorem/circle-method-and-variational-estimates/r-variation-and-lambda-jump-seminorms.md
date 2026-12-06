# $r$-variation seminorm and $\lambda$-jump counting function

The $r$-variation seminorm $V^r$ and $\lambda$-jump counting function $N_\lambda$ quantify oscillation along a sequence $(a_n)_{n \ge 1}$, providing a direct quantitative mechanism to prove almost-everywhere convergence without a dense convergence class.

Let $(a_n)_{n \ge 1}$ be a sequence of complex numbers indexed by $\mathbb{N}_{\ge 1}$.

1. **$r$-variation seminorm:** For any real exponent $r \in [1, \infty)$, the $r$-variation of $(a_n)_{n \ge 1}$ is

$$V^r(a_n : n \ge 1) = \sup \left\{ \left( \sum_{j=1}^J |a_{n_j} - a_{n_{j-1}}|^r \right)^{1/r} : J \ge 1,\ 1 \le n_0 < n_1 < \dots < n_J \right\} \in [0, \infty].$$

2. **$\lambda$-jump counting function:** For any real threshold $\lambda > 0$, the $\lambda$-jump count $N_\lambda(a_n : n \ge 1) \in \mathbb{N} \cup \{\infty\}$ is the supremum of all integers $J \ge 0$ for which there exist indices $1 \le n_0 < n_1 < \dots < n_J$ satisfying $|a_{n_j} - a_{n_{j-1}}| > \lambda$ for every $1 \le j \le J$.

Elementary inequalities connect the two notions: $\lambda N_\lambda(a_n)^{1/r} \le V^r(a_n)$ for all $\lambda > 0$ and $r \ge 1$. If $V^r(a_n : n \ge 1) < \infty$ for some $r < \infty$, then $(a_n)_{n \ge 1}$ converges.

## Remarks

Derived here, and not stated by the cited sources: if $N_\lambda(a_n : n \ge 1) < \infty$ for every $\lambda > 0$, then $(a_n)_{n \ge 1}$ is a Cauchy sequence, since a sequence that is not Cauchy has, for some $\lambda > 0$, infinitely many disjoint pairs of indices whose values differ by more than $\lambda$.

## Depends on

None.

## Proof depends on

None.

## Sources

- J. Bourgain, *Pointwise ergodic theorems for arithmetic sets*, Publ. Math. IHÉS 69 (1989), 5–41, §7, [DOI: 10.1007/bf02698838](https://doi.org/10.1007/bf02698838).
- R. L. Jones, A. Seeger, and J. Wright, *Strong variational and jump inequalities in harmonic analysis*, Trans. Amer. Math. Soc. 360(12) (2008), 6711–6742, §1, [DOI: 10.1090/s0002-9947-08-04538-8](https://doi.org/10.1090/s0002-9947-08-04538-8).
