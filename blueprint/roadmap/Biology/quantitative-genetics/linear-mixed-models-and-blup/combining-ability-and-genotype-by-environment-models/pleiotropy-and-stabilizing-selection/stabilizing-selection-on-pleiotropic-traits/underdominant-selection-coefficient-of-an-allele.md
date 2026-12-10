# Underdominant selection coefficient of an allele

This page interprets the one-generation change of allele frequency at a site under stabilizing selection on many traits. It asks which standard selection model this change matches, and what selection coefficient that model gives in terms of the allele's effects on the traits.

Consider a diploid, panmictic Wright–Fisher population of constant size $N$ with free recombination, in which an individual's phenotype $\vec r\in\mathbb R^n$ is the sum of the effects of its alleles over $L\gg1$ sites, and absolute fitness is

$$W(\vec r)=\exp\!\Big(-\frac{\|\vec r\|^2}{2w^2}\Big),$$

with the optimum at the origin, where $w>0$ sets the strength of stabilizing selection. Assume at most two alleles per site, mutation sizes $a=\|\vec a\|$ with $a^2\ll w^2$, and an isotropic distribution of mutational effects $\vec a=(a_1,\dots,a_n)$ in $\mathbb R^n$, where $a_i$ is the allele's effect on the $i$-th trait. At a focal site, let $q$ be the frequency of an allele of effect $\vec a$, let $p=1-q$ be the frequency of the other allele, and let $\Delta q$ be the change of $q$ in one generation, with mean $\mathbb E(\Delta q)$ and variance $\operatorname{Var}(\Delta q)$. At equilibrium these moments are

$$\mathbb E(\Delta q)\approx\frac{a^2}{w^2}\,pq\Big(q-\frac12\Big),\qquad \operatorname{Var}(\Delta q)\approx\frac{pq}{2N}.$$

In the standard viability selection model with underdominance, the heterozygote is less fit than both homozygotes; with selection coefficient $s$, its moments are $\mathbb E(\Delta q)\approx s\,pq(q-\frac12)$ and $\operatorname{Var}(\Delta q)\approx pq/(2N)$. The scaled selection coefficient is $S=2Ns$. The site's contribution to the phenotypic variance is $2a^2pq$.

**Theorem.** These are the moments of viability selection with underdominance and selection coefficient $s=\frac{a^2}{w^2}=\frac1{w^2}\sum_{i=1}^n a_i^2$, $S=2Ns$, so selection on an allele is proportional to the squared length of its effect in trait space, and acts to remove the allele's contribution $2a^2pq$ to the phenotypic variance by pushing rare alleles to loss.

## Proof sketch

Compare the first moment with that of the standard viability selection model with underdominance. With the mean at the optimum, sites decouple. Pleiotropy enters only through the geometry: all mutations with the same $s$ lie on a sphere of radius $w\sqrt s$.

## Sources

- Y. B. Simons, K. Bullaughey, R. R. Hudson, G. Sella, "A population genetic interpretation of GWAS findings for human quantitative traits", PLoS Biol. 16 (2018) e2002985, section "Allelic dynamic" (comparison with the standard viability selection model) and Equation (7) in section "The relationship between selection and effect size", <https://doi.org/10.1371/journal.pbio.2002985>, PMCID PMC5871013.
