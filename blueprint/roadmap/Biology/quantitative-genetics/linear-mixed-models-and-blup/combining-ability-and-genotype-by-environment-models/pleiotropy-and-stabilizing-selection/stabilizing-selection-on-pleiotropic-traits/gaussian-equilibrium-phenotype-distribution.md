# Gaussian equilibrium phenotype distribution

This page concerns a population whose traits are under stabilizing selection in a multidimensional trait space, with mutation and drift. It asks what form the distribution of phenotypes takes at equilibrium and how wide it is compared with the width of the fitness function.

Consider a diploid, panmictic Wright–Fisher population of constant size $N$ with free recombination, in which an individual's phenotype $\vec r\in\mathbb R^n$ is the sum of the effects of its alleles over $L\gg1$ sites, $\vec r=\sum_{l=1}^L(\vec a_l+\vec a_l')$, where $\vec a_l$ and $\vec a_l'$ are the phenotypic effects of the parents' alleles at site $l$, and absolute fitness is

$$W(\vec r)=\exp\!\Big(-\frac{\|\vec r\|^2}{2w^2}\Big),$$

with the optimum at the origin, where $w>0$ sets the strength of stabilizing selection. Assume at most two alleles per site ($\theta=4Nu\ll1$, where $u$ is the mutation rate per site), a per-gamete mutation rate $U=Lu$ with $1\gg U\gg 1/(2N)$, mutation sizes $a=\|\vec a\|$ with $a^2\ll w^2$, and an isotropic distribution of mutational effects $\vec a$ in $\mathbb R^n$ (invariant under rotations: for each size $a$, the direction of $\vec a$ is uniformly distributed on the sphere of radius $a$ in $\mathbb R^n$). Write $\sigma^2$ for the genetic variance of the phenotypic distances from the optimum, $I_n$ for the $n\times n$ identity matrix, and $\mathcal N(0,\sigma^2 I_n)$ for the multivariate normal distribution on $\mathbb R^n$ with mean $0$ and covariance matrix $\sigma^2 I_n$.

**Theorem.** Under these assumptions, at equilibrium the phenotype distribution is approximately $\mathcal N(0,\sigma^2 I_n)$ with $\sigma^2\ll w^2$.

## Sources

- Y. B. Simons, K. Bullaughey, R. R. Hudson, G. Sella, "A population genetic interpretation of GWAS findings for human quantitative traits", PLoS Biol. 16 (2018) e2002985, section "The phenotypic distribution", Equation (3), <https://doi.org/10.1371/journal.pbio.2002985>, PMCID PMC5871013.
