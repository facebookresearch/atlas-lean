# Kim–Nielsen $\omega$ statistic for the LD signature of a selective sweep

Let a genomic window contain $S$ segregating sites in physical order, and let $r_{ij}^2$ be real numbers for the pairs of sites $i < j$; for a sample of haplotypes they are the [squared correlations $r^2$](r-sq.md) (linkage disequilibrium) between the allelic states of the sample at sites $i$ and $j$. For a natural number $\ell$ let $L$ be the first $\ell$ sites (all $S$ of them if $\ell \ge S$) and $R$ the sites after them. The **$\omega$ statistic** of the split $\ell$ is the expression below, taken for every $\ell$. When some pair lies within a side and some pair straddles the split, it compares average LD within the two sides with average LD across them:

$$\omega_\ell = \frac{\Big(\binom{\ell}{2} + \binom{S - \ell}{2}\Big)^{-1} \Big(\sum_{i < j \in L} r_{ij}^2 + \sum_{i < j \in R} r_{ij}^2\Big)}{\big(\ell (S - \ell)\big)^{-1} \sum_{i \in L} \sum_{j \in R} r_{ij}^2},$$

where $S - \ell$ is $0$ when $\ell \ge S$ and a quotient by $0$ is $0$; in particular $\omega_\ell = 0$ when the sum over the pairs straddling the split is $0$.

## Remarks

The source's test statistic is the maximum of $\omega_\ell$ over the splits $\ell \in \{2, \dots, S - 2\}$, [$\omega_{\max}$](omega-max.md), which [is attained at a split](exists-omega-eq-omega-max.md) when $S \ge 4$.

Large values of $\omega_{\max}$, calibrated against neutral coalescent simulations with matching demography, indicate a recent selective sweep near the maximizing split.

The authors expect stronger association within flanks than across them (Kim and Nielsen 2004, Abstract).

## Expansion

Kim and Nielsen predict the pattern of LD after a sweep with a genealogical approach and examine it by simulation. In the cited simulations, association tends to be stronger between sites on the same side of the selected site than between sites on opposite sides, and a large $\omega_\ell$ at a split near the selected site reflects this. It is a tendency of the simulated samples: the lineages on one side need not share one recombination history, the recombination events on the two sides are not claimed to be independent, and a uniform recombination rate does not by itself guarantee a particular value of $\omega_\ell$ without selection. When the sum over the pairs straddling the split is $0$, the value is $0$. The authors also fold LD into a composite-likelihood sweep test; including LD improves power only modestly over tests using the spatial distribution and frequencies of polymorphisms alone.

## Sources

- Y. Kim and R. Nielsen, "Linkage disequilibrium as a signature of selective sweeps", Genetics 167 (2004), 1513–1524, <https://doi.org/10.1534/genetics.103.025387> (PMC1470945), section "Patterns of LD revealed by simple summary statistics", equation (1).
