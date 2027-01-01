# Mutant fixation weighted by environment size

Let $E$ be a [Moran environment](environment.md) with $N \ge 1$ sites partitioned into $m$ nonempty environments. The rates in environment $i$ are positive real numbers $a_i$ for mutants (type $A$) and $b_i$ for residents (type $B$).

Let $N_i$ be the number of sites in environment $i$ and $\rho_{e_i,A}(E)$ the [fixation probability from one mutant there](fixation-by-environment.md), with residents elsewhere. The fixation probability for a uniformly placed mutant is

$$\rho_A^N(E) = \frac{1}{N}\sum_{i=0}^{m-1} N_i\,\rho_{e_i,A}(E).$$

This is the [average over starting sites](../../fixation-prob-eq-average.md). For $N=1$ the mutant is already fixed and the probability is $1$.

## Remarks

**The source's claims beyond the statement above.**

Kaveh, McAvoy and Nowak write the fixation probabilities as $\rho_A^N(f_N,g_N)$ and $\rho_A^N(g_N,f_N)$ (Section 2, Eq. (3)). Here the argument is the full environment $E$ or its [exchange](exchange-rates.md). The [mutant mass function](mutant-mass.md) $f_N$ and the [resident mass function](resident-mass.md) $g_N$ alone do not determine fixation: the [two-site formula](two-site-mutant-fixation.md) depends on how the rates are paired.

## Sources

- K. Kaveh, A. McAvoy, M. A. Nowak, "Environmental fitness heterogeneity in the Moran process", Royal Society Open Science (2019), <https://doi.org/10.1098/rsos.181661> (PMC6366185).
