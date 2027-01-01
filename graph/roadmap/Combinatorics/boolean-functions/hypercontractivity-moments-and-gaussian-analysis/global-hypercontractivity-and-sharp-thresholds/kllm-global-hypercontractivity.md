# Keevash–Lifshitz–Long–Minzer: hypercontractivity for global functions

There is an absolute constant $C$ such that for every $0 < p \le 1/2$, every $r \ge 1$ and every $f : (\{0,1\}^n, \mu_p) \to \mathbb{R}$ of degree at most $r$ whose [generalized influences](generalized-influence.md) satisfy $I_S(f) \le \delta$ for all $S$ with $|S| \le r$,

$$
\|f\|_4^4 \le C^{r}\, \delta\, \|f\|_2^2.
$$

Equivalently, for global functions the noise operator $T_\rho$ with an absolute constant $\rho$ (independent of $p$) is hypercontractive from $L^2$ to $L^4$ up to the globalness loss, in contrast with the general case.

## Proof sketch

Use a fourth-moment inequality for the biased cube in terms of generalized influences. Globalness bounds the contributions of the small coordinate sets in this estimate.

## Depends on

- [Generalized influence on the p-biased cube](generalized-influence.md)

## Proof depends on

- [Ordinary hypercontractivity degrades as p tends to zero](failure-of-hypercontractivity-small-p.md)

## Sources

- P. Keevash, N. Lifshitz, E. Long, D. Minzer, "Hypercontractivity for global functions and sharp thresholds", Journal of the American Mathematical Society 37 (2024), arXiv:1906.05568.
