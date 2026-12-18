# Likelihood-ratio estimation from sampled local trees

Fix observed DNA sequence data $D$, a focal site $k$, and a selection coefficient $s$, with $s=0$ denoting neutrality. An ancestral recombination graph records the ancestry and recombination events of the sampled chromosomes; its local tree at $k$ traces only their ancestry at that site. Let $p_s$ and $p_0$ be the model densities of the local tree at $k$ under $s$ and under neutrality, with respect to the same reference measure. For an integer $M\ge 1$, let $g_1,\ldots,g_M$ be the local trees at $k$ extracted from $M$ draws of the ancestral recombination graph from its neutral posterior given $D$. Assume $p_0(g_m)>0$ and both densities are finite at each sampled tree. If the genealogy-integrated likelihood at neutrality is positive, the sampled-local-tree approximation to the ratio of the integrated likelihood at $s$ to that at neutrality is defined by

$$
\widehat{\mathrm{LR}}(s)=\frac{1}{M}\sum_{m=1}^{M}\frac{p_s(g_m)}{p_0(g_m)}.
$$

## Depends on

- [The genealogy-integrated likelihood](genealogy-integrated-likelihood.md)

## Proof depends on

None.

## Sources

- A. J. Stern, P. R. Wilton and R. Nielsen, An approximate full-likelihood method for inferring selection and allele frequency trajectories from DNA sequence data, PLoS Genet. 15 (2019), e1008384, doi:10.1371/journal.pgen.1008384, Materials and methods, Importance sampling to estimate the likelihood function, Eq. (18), p. 11.
