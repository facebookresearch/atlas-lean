# Q_ST for additive expression traits

This page asks which measure of between-population differentiation for an additive quantitative trait, such as normalized gene expression, can be compared with single-locus allele-frequency differentiation between the same populations.

Let $F$ be the proportion of the total variance in gene expression that is due to differences between populations. Let $F_{ST}$ be the single-locus fixation index, the measure of allele-frequency differentiation between populations at one genetic marker. A trait is additive when its genetic effects add across the two haploid genomes of an individual.

**Proposition.** If $F$ is the proportion of expression variance due to population differences, the quantity comparable to $F_{ST}$ for an additive trait is $Q_{ST} = F/(2 - F)$.

## Expansion

For $Q_{ST}$: writing $V_B$ and $V_W$ for between- and within-population variance, $F = V_B/(V_B + V_W)$ and $Q_{ST} = V_B/(V_B + 2V_W) = F/(2 - F)$, the factor $2$ reflecting two haploid genomes per individual.

## Sources

- A. L. Price, N. Patterson, D. C. Hancks, S. Myers, D. Reich, V. G. Cheung and R. S. Spielman, "Effects of cis and trans genetic ancestry on gene expression in African Americans", *PLoS Genetics* 4 (2008), e1000294, Materials and Methods, section "Computation of Q_ST", <https://doi.org/10.1371/journal.pgen.1000294> (PMC2586034).
