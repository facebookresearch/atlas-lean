# Adair cumulative, stepwise, and independent-site constants

When all intermediate Adair coefficients are positive, cumulative constants equal products of stepwise (Klotz) constants; for $N$ identical independent sites with microscopic association constant $K$, the cumulative constants carry binomial statistical factors and fractional saturation reduces to the single-site hyperbolic isotherm.

**Setting.** Consider an [Adair binding polynomial and fractional saturation](adair-binding-polynomial.md) $P(x) = \sum_{i=0}^N \beta_i x^i$ ($N \ge 1$, $\beta_0 = 1$, $\beta_i \ge 0$, $\beta_N > 0$).

**Lemma.**

1. *Cumulative–stepwise equivalence.* The stepwise constants $K_i = \beta_i / \beta_{i-1}$ ($i = 1, \dots, N$) are all well defined and positive if and only if $\beta_1, \dots, \beta_{N-1} > 0$. In that case,

    $$
    \beta_i = \prod_{j=1}^i K_j \qquad (i = 1, \dots, N).
    $$

2. *Identical independent sites.* Suppose a macromolecule has $N$ identical independent sites, each with microscopic site association constant $K > 0$ (no site–site interaction energy, so each $i$-element subset $I \subseteq \{1, \dots, N\}$ carries microscopic weight $K^i$). Then for every $i = 0, \dots, N$ and $x \ge 0$:

    $$
    \beta_i = \binom{N}{i} K^i, \qquad K_i = \frac{N - i + 1}{i}\,K \quad (1 \le i \le N),
    $$

    $$
    P(x) = (1 + K x)^N, \qquad p_i(x) = \binom{N}{i} \theta^i (1 - \theta)^{N - i}, \qquad Y(x) = \theta = \frac{K x}{1 + K x},
    $$

    so the ligation-state distribution is $\mathrm{Binomial}(N, \theta)$ and $Y(x)$ equals the single-site hyperbolic isotherm.

## Depends on

- [Adair binding polynomial and fractional saturation](adair-binding-polynomial.md)

## Proof depends on

- [Adair binding polynomial and fractional saturation](adair-binding-polynomial.md)

## Related topics

- [Equilibrium occupancy of one class of independent binding sites](../ligand-binding-equilibria/single-class-binding-isotherm.md) treats the single-site hyperbolic isotherm directly.

## Proof sketch

Part 1 is immediate by telescoping $\prod_{j=1}^i (\beta_j / \beta_{j-1}) = \beta_i / \beta_0 = \beta_i$, with positivity of $\beta_1, \dots, \beta_{N-1}$ necessary and sufficient for every ratio $K_i = \beta_i / \beta_{i-1}$ ($1 \le i \le N$) to have nonzero denominator and positive value (since $\beta_0 = 1$ and $\beta_N > 0$). For part 2, summing $K^i$ over all $\binom{N}{i}$ subsets of size $i$ gives $\beta_i = \binom{N}{i} K^i$, whence $K_i = \beta_i / \beta_{i-1} = \frac{N - i + 1}{i} K$ and $P(x) = \sum_{i=0}^N \binom{N}{i} (K x)^i = (1 + K x)^N$ by the binomial theorem. Setting $\theta = K x / (1 + K x)$ gives $1 - \theta = 1 / (1 + K x)$ and $p_i(x) = \binom{N}{i} \theta^i (1 - \theta)^{N - i}$, whose mean is $N \theta$, yielding $Y(x) = \theta$.

## Sources

- M. I. Stefan and N. Le Novère, "Cooperative binding", *PLoS Computational Biology* 9(6) (2013), e1003106, <https://doi.org/10.1371/journal.pcbi.1003106> (PMC3699289): sections "The Adair Equation" and "The Klotz Equation" (stepwise constants and statistical factors for identical independent sites).
- N. Kaihnsa, Y. Ren, M. Safey El Din and J. W. R. Martini, "Cooperativity, absolute interaction, and algebraic optimization", *Journal of Mathematical Biology* 81(4–5) (2020), 1169–1191, <https://doi.org/10.1007/s00285-020-01540-8> (PMC7557646): Section 2, Definition 2.2 ($a_k = \sum_{|I|=k} \prod_{I' \subseteq I} w_{I'}$). The specialization $w_i = K$, $w_I = 1$ for $|I| > 1$, giving $a_k = \binom{N}{k} K^k$, is derived in the proof sketch; the source does not state it.
- H. Abeliovich, "An empirical extremum principle for the Hill coefficient in ligand-protein interactions showing negative cooperativity", *Biophysical Journal* 89(1) (2005), 76–79, <https://doi.org/10.1529/biophysj.105.060194> (PMC1366580): section "Theory" (binomial distribution for $N$ noncooperative identical sites).
