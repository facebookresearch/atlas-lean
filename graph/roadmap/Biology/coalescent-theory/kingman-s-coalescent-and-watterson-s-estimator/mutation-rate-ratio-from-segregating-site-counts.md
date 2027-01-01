# Mutation-rate ratio from segregating-site counts

**Source statement.** The source estimates the adjacent multi-nucleotide rate as $\mu_{\mathrm{MNV}} = \mu_{\mathrm{SNV}} \cdot N_{\mathrm{ratio}}$, with $N_{\mathrm{ratio}}$ the number of adjacent one-step MNV sites divided by the number of SNV sites, "under the Watterson estimator model". It states neither the expectation identity below nor any target-size factor; those, and the general estimator $\hat\mu_2$, are derived on this page.

**Derived statement.** Let a sample of $n$ genomes share one genealogy at each position, and consider two classes of mutational events acting independently on the same genealogies under the infinite-sites model: class 1 with rate $\mu_1$ per target unit over $L_1$ target units, class 2 with rate $\mu_2$ per unit over $L_2$ units (for example single-nucleotide substitutions, with targets single sites, and adjacent multi-nucleotide substitutions, with targets dinucleotides). Let $S_1, S_2$ be the numbers of segregating sites of each class. Assume $n \ge 2$, $L_1, L_2 > 0$ and $\mu_1 L_1 > 0$. If both classes have the same finite, strictly positive expected total branch length $E[L_{\mathrm{tree}}]$, then

$$E[S_c] = \mu_c L_c\, E[L_{\mathrm{tree}}] \quad (c = 1, 2), \qquad \text{hence} \qquad \frac{E[S_2]}{E[S_1]} = \frac{\mu_2 L_2}{\mu_1 L_1},$$

and, when $S_1 > 0$, the moment estimator

$$\hat\mu_2 = \mu_1 \cdot \frac{S_2 / L_2}{S_1 / L_1}$$

converts a known per-site rate of one class into the rate of the other by equating the observed ratio of counts to the ratio of their expectations. The genealogy, effective population size and sample size cancel from the ratio of expectations; only the class-specific target sizes and the counts are needed. The cancellation concerns the population means, not $\hat\mu_2$ itself: $E[S_2/S_1]$ is in general not $E[S_2]/E[S_1]$, and under the Poisson model $S_1 = 0$ has positive probability, where the estimator is undefined.

## Expansion

Conditionally on the genealogy, each class places mutations as a Poisson process on the branches with intensity $\mu_c L_c$ per unit branch length, so $E[S_c \mid \text{tree}] = \mu_c L_c L_{\mathrm{tree}}$, and taking expectations gives the identity; equivalently, the expectations of Watterson's estimates $\hat\theta_c = S_c / H_{n-1}$ stand in the ratio $\mu_2 L_2 / (\mu_1 L_1)$. The key assumptions are neutrality of both classes (or equal selection), no recurrent mutation, and that a multi-nucleotide event is counted only when it arose in one generation. In population data the adjacent variant pairs whose constituent alleles have identical frequencies are kept instead; equal frequencies are a proxy for a joint origin, not a guarantee. The derived estimator includes the factor $L_1/L_2$: it is $\hat\mu_2 = \mu_1 (S_2 / S_1)(L_1 / L_2)$. A genome has about as many dinucleotide positions as sites ($L_2 \approx L_1$), so the estimator is approximately the count-ratio rule $\mu_1 S_2 / S_1$; it is exactly that rule when $L_2 = L_1$. The count-ratio rule is the source's $\mu_{\mathrm{MNV}} = \mu_{\mathrm{SNV}} \cdot N_{\mathrm{ratio}}$; the source does not make the target sizes explicit. With about $1.2 \times 10^{-8}$ per base per generation for single-nucleotide substitutions, the ratio of adjacent multi-nucleotide variant sites to single-nucleotide variant sites in 125,748 exomes and 15,708 genomes gave about $2.94 \times 10^{-11}$ adjacent multi-nucleotide events per dinucleotide per generation, roughly two thirds of a trio-based estimate; per-pattern rates follow by rescaling with the number of reference dinucleotides of each type and coverage.

Statement prerequisites:

- [Expected number of segregating sites](integral-seg-sites.md)
- [Watterson's estimator is unbiased](watterson-unbiased.md)

## Sources

- Q. Wang, E. Pierce-Hoffman, B. B. Cummings, J. Alföldi, L. C. Francioli, L. D. Gauthier et al., "Landscape of multi-nucleotide variants in 125,748 human exomes and 15,708 genomes", Nature Communications (2020), Methods "Defining one-step MNVs and MNVs in repetitive context" and "Estimation of the global MNV rate per substitution pattern" (only $\mu_{\mathrm{MNV}} = \mu_{\mathrm{SNV}} \cdot N_{\mathrm{ratio}}$; the expectation identity for $E[S_c]$, the target sizes $L_c$ and the estimator $\hat\mu_2$ are derived here), <https://doi.org/10.1038/s41467-019-12438-5>, PMCID PMC7253413.
