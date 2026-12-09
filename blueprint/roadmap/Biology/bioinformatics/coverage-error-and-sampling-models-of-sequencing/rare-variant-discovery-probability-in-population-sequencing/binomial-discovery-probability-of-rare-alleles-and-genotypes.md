# Binomial discovery probability of rare alleles and genotypes

**Setting.** A rare variant has population frequency $\phi$ (minor allele frequency, or rare homozygous genotype frequency). Each of $\sigma$ sampled diploid genomes is sequenced, and $c$ is the probability that the variant's position on a given chromosome of a given sample is spanned by at least $\tau$ reads. The variant is *discovered* if it is detected in at least $N$ samples.

**Theorem 1 (rare alleles).** For each sample $i$ and chromosome $j\in\{1,2\}$, let $A_{ij}$ be the event that chromosome $j$ of sample $i$ carries the allele, with $\Pr[A_{ij}]=\phi$, and $C_{ij}$ the event that its position on chromosome $j$ is covered at least $\tau$ times, with $\Pr[C_{ij}]=c$, and all these $4\sigma$ events are mutually independent. The detection event of sample $i$, $D_A=(A_{i1}\cap C_{i1})\cup(A_{i2}\cap C_{i2})$, has

$$\Pr[D_A]=2\phi c-\phi^2c^2.$$

With $K$ the number of samples in which the variant is detected, $K\sim\mathrm{Binomial}(\sigma,\Pr[D_A])$ and the discovery probability is

$$P_v=\Pr[K\ge N]=\sum_{k=N}^{\sigma}\binom{\sigma}{k}\Pr[D_A]^k\bigl(1-\Pr[D_A]\bigr)^{\sigma-k}.$$

**Theorem 2 (rare genotypes).** Let $G_i$ be the event that sample $i$ has a rare genotype of frequency $\phi$, so $\Pr[G_i]=\phi$, with $C_{ij}$ as above, and all these $3\sigma$ events are mutually independent. The genotype is detected in sample $i$ only if both chromosomes are covered, $D_G=G_i\cap C_{i1}\cap C_{i2}$, so $\Pr[D_G]=\phi c^2$; the number of samples in which it is detected is $\mathrm{Binomial}(\sigma, \Pr[D_G])$, and its discovery probability is the same binomial tail with $\Pr[D_G]$ in place of $\Pr[D_A]$.

## Remarks

**Coverage model.** In the source, each genome is sequenced separately to the same haploid redundancy $\rho$, and $c=c(\rho,\tau)$ depends on $\rho$ and on the read-covering threshold $\tau$, which controls sequencing error; the statement uses only the common value $c$. Mutual independence says that the samples are independent and that, within a sample, the alleles (or the genotype) and the coverage of the two chromosomes are independent of one another; in particular the coverage is independent across the two chromosomes and of the variant's presence.

**Design consequence.** The project-wide redundancy is $R=\sigma\rho$. For fixed total redundancy $R$, substituting $\rho=R/\sigma$ makes $P_v$ a function of the sample size $\sigma$ alone; the source shows (Theorem 3; the exception is in its proof, and Eq. (10) in the section on the special case $\tau = 1$ for rare alleles) that for $N=1$ and $N=2$ it has a single interior maximizer $\sigma^*$, necessarily a global maximum, except for rare alleles with $\tau = 1$, where $P_v(\sigma)$ approaches its supremum as $\sigma \to \infty$; its numerical study shows that $\sigma^*$ increases with $R$ and that $P_v$ falls off faster for $\sigma<\sigma^*$ than for $\sigma>\sigma^*$, so fixing the sample size in advance of the sequencing budget is generally suboptimal.

## Sources

- M. C. Wendl, R. K. Wilson, "The theory of discovering rare variants via DNA sequencing", BMC Genomics 10 (2009) 485. <https://doi.org/10.1186/1471-2164-10-485>, PMCID PMC2778663. Theorems 1–3 and their proofs.
