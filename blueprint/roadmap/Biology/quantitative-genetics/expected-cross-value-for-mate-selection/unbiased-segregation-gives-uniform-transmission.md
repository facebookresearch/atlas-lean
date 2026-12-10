# Unbiased segregation gives uniform transmission

This page concerns the inheritance distribution under unbiased segregation. In that case the first locus of a gamete is equally likely to be copied from either parental haplotype. It asks how likely each later locus is to come from each haplotype, whatever the recombination frequencies between loci.

**Inheritance distribution.** A random vector $J\in\{0,1\}^N$ follows $\mathcal I(r,\alpha_0)$, with recombination frequencies $r\in[0,0.5]^{N-1}$ between consecutive loci, if $\Pr(J_1=0)=\alpha_0$ and, for $i\ge2$, conditionally on the earlier loci,

$$\Pr(J_i=J_{i-1}\mid J_1,\dots,J_{i-1})=1-r_{i-1},\qquad \Pr(J_i=1-J_{i-1}\mid J_1,\dots,J_{i-1})=r_{i-1}.$$

So the probability of a switch between loci $i-1$ and $i$ is $r_{i-1}$, whatever the states of the earlier loci. Here $J_i=0$ means locus $i$ of the gamete is copied from the first haplotype and $J_i=1$ from the second. Unbiased segregation means $\alpha_0=1/2$, and $\mathbb E$ denotes expectation.

**Proposition.** Let $J\sim\mathcal I(r,\alpha_0)$. Under unbiased segregation ($\alpha_0=1/2$), $\Pr(J_i=0)=\Pr(J_i=1)=\mathbb E J_i=1/2$ for every locus, whatever $r$.

## Sources

- Ahadi P, Balasundaram B, Borrero JS, Chen C, "Development and optimization of expected cross value for mate selection problems" (2024), Corollary 1, <https://doi.org/10.1038/s41437-024-00697-y>, PMCID PMC11286873.
