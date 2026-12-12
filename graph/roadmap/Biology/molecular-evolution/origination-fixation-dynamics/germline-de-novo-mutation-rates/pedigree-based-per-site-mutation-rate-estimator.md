# Pedigree-based per-site mutation rate estimator

**Setting.** A parent-offspring trio of a diploid species is sequenced, and a pipeline reports $n$ candidate de novo mutations (DNMs) in the offspring. Let $\mathrm{FDR}$ be the fraction of candidates that are false positives, $\mathrm{CG}$ the callable genome, "the number of sites where a DNM would have been detected if it was there" ("Callable genome"), and $\mathrm{FNR}$ the fraction of true DNMs at callable sites that the remaining candidate filters miss.

**Estimator.** Assuming the per-site mutation rate is the same at callable and non-callable sites, the per-site per-generation mutation rate is estimated by

$$\hat\mu = \frac{n\,(1 - \mathrm{FDR})}{2 \cdot \mathrm{CG} \cdot (1 - \mathrm{FNR})}.$$

**Estimating the false-negative rate from an allelic-balance filter.** If candidates are required to have an allelic balance (alternate read fraction) inside an interval, a true DNM is missed whenever a true heterozygote's allelic balance falls outside it. Inherited sites that must be heterozygous in the offspring (one parent homozygous reference, the other homozygous alternate) give, "assuming that this bias occurs at the same rate at DNMs and heterozygous sites in the offspring" ("Assessing false-negatives"),

$$\widehat{\mathrm{FNR}} = \frac{\#\{\text{true heterozygous sites outside the allelic-balance interval}\}}{\#\{\text{true heterozygous sites}\}}.$$

Alternatively, "the denominator can be estimated based on a probability to detect a DNM at a site, given various parameters at that site", and then "there is no clear distinction between *CG* and FNR as the latter is part of the *CG* estimation": "Specifically, Besenbacher et al., 2019 used inherited variants to estimate the probability that a DNM at a given site would pass all filters conditional on the depth of each individual. They then summed these probabilities to calculate the number of callable sites in the genome." ("Assessing false-negatives"). Write $\pi_s$ for that probability at site $s$. The two transmitted copies of each site keep the factor $2$, so the denominator becomes $2\sum_s \pi_s$:

$$\hat\mu = \frac{n\,(1 - \mathrm{FDR})}{2\sum_s \pi_s}.$$

## Related topics

- [Estimate eq callable](../estimate-eq-callable.md)
- [Effective Exposure eq callable](../effective-exposure-eq-callable.md)

## Sources

- L. A. Bergeron, S. Besenbacher, T. Turner, C. J. Versoza, R. J. Wang, A. L. Price, E. Armstrong, M. Riera, J. Carlson, H. Chen, M. W. Hahn, et al., *The Mutationathon highlights the importance of reaching standardization in estimates of pedigree-based germline mutation rates*, eLife 11 (2022), e73577, <https://doi.org/10.7554/eLife.73577>, PMCID PMC8830884. Results, "Step 5: Mutation rate estimation" (the estimator), "Callable genome" and "Assessing false-negatives" (allelic-balance FNR and site-wise detection probabilities).
- S. Besenbacher, C. Hvilsom, T. Marques-Bonet, T. Mailund and M. H. Schierup, *Direct estimation of mutations in great apes reconciles phylogenetic dating*, Nature Ecology & Evolution 3 (2019), 286–292, <https://doi.org/10.1038/s41559-018-0778-x>.
