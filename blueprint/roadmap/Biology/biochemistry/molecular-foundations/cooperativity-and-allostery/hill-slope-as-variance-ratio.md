# Hill slope as a ratio of occupancy variances

For any Adair binding polynomial against free ligand, the local Hill slope at any positive concentration equals the variance of the number of bound ligands divided by $N Y(1 - Y)$, the binomial variance for $N$ identical independent sites at the same saturation; it equals $1$ for identical independent sites, never exceeds $N$, and equals $N$ in the all-or-none limit.

**Setting.** Let $P(x) = \sum_{i=0}^N \beta_i x^i$ be an [Adair binding polynomial](adair-binding-polynomial.md) ($N \ge 1$, $\beta_0 = 1$, $\beta_i \ge 0$, $\beta_N > 0$) with species fractions $p_i(x)$, mean occupancy $\langle i \rangle(x)$, fractional saturation $Y(x) = \langle i \rangle(x)/N \in (0, 1)$, and occupancy variance $\mathrm{Var}(i) = \sum_{i=0}^N (i - \langle i \rangle)^2 p_i$ at free ligand concentration $x > 0$. Define the **local Hill slope** by

$$
n_H(x) = \frac{d}{d\ln x}\,\ln\frac{Y(x)}{1 - Y(x)} \qquad (x > 0).
$$

(Taking $\ln(x / x^\circ)$ for any fixed reference concentration $x^\circ > 0$ leaves $n_H(x)$ unchanged.)

**Theorem.** For every $x > 0$:

1. *Variance-ratio identity.*

    $$
    n_H(x) = \frac{\operatorname{Var}(i)(x)}{N\,Y(x)\big(1 - Y(x)\big)} > 0.
    $$

2. *Identical independent sites.* If $\beta_i = \binom{N}{i} K^i$ for some $K > 0$ ($i = 0, \dots, N$), then $\operatorname{Var}(i)(x) = N Y(x)(1 - Y(x))$ and hence $n_H(x) = 1$ for every $x > 0$.

3. *Site-count upper bound and all-or-none equality.* For every $x > 0$,

    $$
    n_H(x) \le N,
    $$

    and $n_H(x) = N$ in the all-or-none case in which only the unliganded and fully liganded species are populated ($\beta_1 = \dots = \beta_{N-1} = 0$).

## Depends on

- [Adair binding polynomial and fractional saturation](adair-binding-polynomial.md)

## Proof depends on

- [Adair cumulative, stepwise, and independent-site constants](adair-cumulative-stepwise-and-independent-site-constants.md)
- [Mean occupancy as a logarithmic derivative of the binding polynomial](mean-occupancy-as-logarithmic-derivative.md)
- [Species-fraction derivative and occupancy variance of a binding polynomial](species-fraction-derivative-and-occupancy-variance.md)

## Proof sketch

By [species-fraction derivative and occupancy variance of a binding polynomial](species-fraction-derivative-and-occupancy-variance.md), $0 < Y(x) < 1$ is smooth in $\ln x$ with $dY/d\ln x = \operatorname{Var}(i)(x)/N > 0$. Differentiating $\ln(Y/(1 - Y))$ gives

$$
n_H(x) = \frac{1}{Y(x)\big(1 - Y(x)\big)}\,\frac{dY}{d\ln x} = \frac{\operatorname{Var}(i)(x)}{N\,Y(x)\big(1 - Y(x)\big)} > 0,
$$

proving part 1. Under the hypothesis of part 2, [Adair cumulative, stepwise, and independent-site constants](adair-cumulative-stepwise-and-independent-site-constants.md) shows that $i$ is $\mathrm{Binomial}(N, Y(x))$, whose variance is $N Y(x)(1 - Y(x))$, giving $n_H(x) = 1$. For part 3, every $i \in \{0, \dots, N\}$ satisfies $i(N - i) \ge 0$, so $\sum_{i=0}^N i(N - i) p_i(x) \ge 0$, equivalently

$$
\operatorname{Var}(i)(x) = \sum_{i=0}^N i^2 p_i(x) - \langle i \rangle(x)^2 \le N\langle i \rangle(x) - \langle i \rangle(x)^2 = N^2 Y(x)\big(1 - Y(x)\big).
$$

Dividing by $N Y(x)(1 - Y(x))$ yields $n_H(x) \le N$; when $\beta_1 = \dots = \beta_{N-1} = 0$, every intermediate $p_i(x)$ vanishes so the inequality is an equality, giving $n_H(x) = N$.

## Sources

- H. Abeliovich, "An empirical extremum principle for the Hill coefficient in ligand-protein interactions showing negative cooperativity", *Biophysical Journal* 89(1) (2005), 76–79, <https://doi.org/10.1529/biophysj.105.060194> (PMC1366580): Introduction and section "Theory", Eqs. (3)–(7) (variance ratio, binomial interpretation, and $n_H \le N$ with equality in the infinite-cooperativity all-or-none limit).
- M. I. Stefan and N. Le Novère, "Cooperative binding", *PLoS Computational Biology* 9(6) (2013), e1003106, <https://doi.org/10.1371/journal.pcbi.1003106> (PMC3699289): section "The Hill Equation" (Hill plot and site-count upper bound).
