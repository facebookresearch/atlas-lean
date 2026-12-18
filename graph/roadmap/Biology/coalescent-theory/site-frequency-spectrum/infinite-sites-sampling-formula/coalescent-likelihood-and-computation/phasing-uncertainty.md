# Phasing uncertainty

Coalescent hidden Markov methods that take haplotypes as input need phased data, while sequencing gives unphased genotypes, and computationally phased haplotypes contain switch errors. Browning and Browning (2011, Box 2) measure switch error by the number of switches needed to turn the inferred phase of an individual into the true phase, divided by the number of opportunities for a switch, the number of heterozygous markers minus one. Terhorst, Kamm and Song (2017) show by simulation that switch errors at rates of $1\%$ and $5\%$, approximate bounds for existing phasing algorithms, make MSMC estimates of recent population size diverge, by up to four orders of magnitude over the last 3 ky for $n = 4$ (Results and Figure 1). Their method SMC++ uses as observations, at each site, the number $a \in \{0, 1, 2\}$ of derived alleles in one distinguished diploid individual and the number $b$ of derived alleles among the remaining $n - 2$ haplotypes (Online Methods); both counts are unchanged by any permutation of the alleles within individuals, so the likelihood, and hence the estimate, does not depend on phase, and the same holds for methods based on the site-frequency spectrum alone, such as dadi. Phase invariance is thus a property of the observation model, distinct from robustness to switch errors measured in simulation.

## Expansion

- Invariance under within-individual allele permutations for general observations depending only on derived-allele counts, and the resulting invariance of their likelihoods, including spectrum-only likelihoods such as dadi. The SMC++ result covers the distinguished-pair case.
- A likelihood that sums over all phase configurations compatible with the observed genotypes, and a haplotype-based likelihood that incorporates an explicit switch-error channel. The simulation channel specifies how to generate corrupted haplotypes, not how to construct or fit either likelihood.
- The empirical MSMC comparison under the sawtooth demography at haploid sample size $n=4$: recent effective population size estimates with true phase and with simulated switch errors at $1\%$ and $5\%$ (Terhorst, Kamm and Song, Results, “Effect of phasing error,” and Figure 1). The comparison is specific to the simulated setting.

## Depends on

- [Phase configurations compatible with a diploid genotype](diploid-phase-configurations.md)
- [Switch-error rate between diploid phase configurations](switch-error-rate.md)
- [SMC++: a distinguished pair with the conditioned site-frequency spectrum](smc-plus-plus-conditioned-site-frequency-spectrum.md)

## Proof depends on

- [Phase invariance of the SMC++ likelihood](smcpp-phase-invariant-likelihood.md)
- [The simulated switch-error channel for a haplotype pair](simulated-switch-error-channel.md)

## Sources

- J. Terhorst, J. A. Kamm and Y. S. Song, Robust and scalable inference of population history from hundreds of unphased whole genomes, Nat. Genet. 49 (2017; online 2016), 303–309, Results (Figure 1) and Online Methods. <https://doi.org/10.1038/ng.3748>
- S. R. Browning and B. L. Browning, Haplotype phasing: existing methods and new developments, Nat. Rev. Genet. 12 (2011), 703–714, Box 2. <https://doi.org/10.1038/nrg3054>
