# Moments of allele-frequency change at a site

This page concerns a single segregating site in a population at equilibrium under stabilizing selection on many traits. It asks how the frequency of an allele at that site changes in one generation, in mean and in variance.

Consider a diploid, panmictic Wright–Fisher population of constant size $N$ with free recombination, in which an individual's phenotype $\vec r\in\mathbb R^n$ is the sum of the effects of its alleles over $L\gg1$ sites, $\vec r=\sum_{l=1}^L(\vec a_l+\vec a_l')$, where $\vec a_l$ and $\vec a_l'$ are the phenotypic effects of the parents' alleles at site $l$, and absolute fitness is

$$W(\vec r)=\exp\!\Big(-\frac{\|\vec r\|^2}{2w^2}\Big),$$

with the optimum at the origin, where $w>0$ sets the strength of stabilizing selection. Assume at most two alleles per site ($\theta=4Nu\ll1$, where $u$ is the mutation rate per site), a per-gamete mutation rate $U=Lu$ with $1\gg U\gg 1/(2N)$, mutation sizes $a=\|\vec a\|$ with $a^2\ll w^2$, and an isotropic distribution of mutational effects $\vec a$ in $\mathbb R^n$ (invariant under rotations: for each size $a$, the direction of $\vec a$ is uniformly distributed on the sphere of radius $a$ in $\mathbb R^n$). Write $\sigma^2$ for the genetic variance of the phenotypic distances from the optimum. At equilibrium the phenotypes are approximately normal around the optimum, with covariance $\sigma^2$ times the identity and $\sigma^2\ll w^2$. At a focal site, let $q$ be the frequency of an allele of effect $\vec a$, let $p=1-q$ be the frequency of the other allele, and let $\Delta q$ be the change of $q$ in one generation. Here $\mathbb E$ and $\operatorname{Var}$ are its mean and variance over one generation of reproduction.

**Theorem.** At this equilibrium, an allele of effect $\vec a$ at frequency $q=1-p$ changes in one generation with $\mathbb E(\Delta q)\approx\frac{a^2}{w^2}\,pq\Big(q-\frac12\Big)$ and $\operatorname{Var}(\Delta q)\approx\frac{pq}{2N}$.

## Proof sketch

The background contribution $\vec R$ from all other sites is Gaussian, centred at $-2q\vec a$ so that the population mean sits at the optimum. Averaging the fitnesses of the three genotypes at the focal site over this background and expanding to first order in $a^2/w^2$ and $\sigma^2/w^2$ gives the first moment; drift supplies the second. With the mean at the optimum, sites decouple, and only the curvature of the fitness surface at the optimum matters, so the result does not depend on the Gaussian form of $W$.

## Sources

- Y. B. Simons, K. Bullaughey, R. R. Hudson, G. Sella, "A population genetic interpretation of GWAS findings for human quantitative traits", PLoS Biol. 16 (2018) e2002985, section "Allelic dynamic", Equations (5) and (6), <https://doi.org/10.1371/journal.pbio.2002985>, PMCID PMC5871013.
