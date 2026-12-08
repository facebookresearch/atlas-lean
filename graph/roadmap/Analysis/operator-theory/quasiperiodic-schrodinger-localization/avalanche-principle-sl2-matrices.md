# Goldstein–Schlag avalanche principle for $\mathrm{SL}_2(\mathbb{R})$ matrix products

If matrices $A_1, \dots, A_n \in \mathrm{SL}_2(\mathbb{R})$ have large norms $\|A_j\| \ge \mu$ and consecutive pairs suffer little norm cancellation, then $\log \|A_n \cdots A_1\|$ is closely approximated by a telescoping sum of pair norms.

There exist absolute constants $C > 0$ and $\mu_0 > 1$ such that the following holds. Let $n \ge 2$ be an integer, let $\mu \ge \max(\mu_0, n)$, and let $A_1, \dots, A_n \in \mathrm{SL}_2(\mathbb{R})$ satisfy:

1. **Large individual norms:** $\|A_j\| \ge \mu$ for every $1 \le j \le n$;
2. **Limited pairwise cancellation:** for every $1 \le j \le n - 1$,

$$\bigl| \log \|A_{j+1} A_j\| - \log \|A_{j+1}\| - \log \|A_j\| \bigr| < \frac{1}{2} \log \mu.$$

Then the logarithm of the $n$-fold product norm obeys the deterministic expansion

$$\left| \log \|A_n \cdots A_1\| + \sum_{j=2}^{n-1} \log \|A_j\| - \sum_{j=1}^{n-1} \log \|A_{j+1} A_j\| \right| \le C \frac{n}{\mu}.$$

The avalanche principle is purely deterministic and relies on the singular-value geometry of $\mathrm{SL}_2(\mathbb{R})$: because $\det A_j = 1$, a large operator norm $\|A_j\| \ge \mu$ forces the smaller singular value to be $\|A_j\|^{-1} \le \mu^{-1}$, so each normalized matrix $A_j / \|A_j\|$ is within $O(\mu^{-2})$ of a rank-$1$ matrix and angles between successive singular directions propagate without catastrophic cancellation.

## Depends on

None.

## Proof depends on

None.

## Sources

- M. Goldstein and W. Schlag, *Hölder continuity of the integrated density of states for quasi-periodic Schrödinger equations and averages of shifts of subharmonic functions*, Ann. of Math. 154(1) (2001), 155–203, Proposition 2.2, [DOI: 10.2307/3062114](https://doi.org/10.2307/3062114).
- J. Bourgain, *Green's Function Estimates for Lattice Schrödinger Operators and Applications*, Princeton University Press (2005), [DOI: 10.1515/9781400837144](https://doi.org/10.1515/9781400837144).
