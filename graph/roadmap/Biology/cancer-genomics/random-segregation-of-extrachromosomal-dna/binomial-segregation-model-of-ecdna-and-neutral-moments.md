# Binomial segregation model of ecDNA copy number and its neutral moments

Extrachromosomal DNA (ecDNA) elements lack centromeres and are split at random between daughter cells. Model a growing cell population in continuous time in which every cell divides at rate $1$, with time measured in generations. A dividing cell with $i$ ecDNA copies first replicates them to $2i$, and one daughter receives $k \sim \mathrm{Bin}(2i, 1/2)$ copies while the other receives $2i - k$. Cells with no ecDNA produce only ecDNA-free daughters.

Write $N_k(t)$ for the expected number of cells with $k \in \mathbb{N}$ copies at time $t \ge 0$, and

$$p_{i,k} = \binom{2i}{k}\, 2^{-2i}$$

for the probability that a daughter of a cell with $i$ copies receives $k$ copies, the mass at $k$ of $\mathrm{Bin}(2i, 1/2)$; it is $0$ for $2i < k$, and $p_{0,k} = 1$ for $k = 0$ and $0$ otherwise. The model is the following. The family $(N_k)_{k \in \mathbb{N}}$ of real functions is a *neutral solution* when, for every $t \ge 0$:

- $N_k(t) \ge 0$ for every $k$;
- the population $N(t) = \sum_k N_k(t)$ is finite;
- each $N_k$ is differentiable at $t$ (from the right at $t = 0$) with

$$\frac{dN_k}{dt} = -N_k + 2\sum_{i \ge \lceil k/2\rceil} N_i\, p_{i,k}.$$

A division of a cell with $i$ copies removes it and adds two daughters, each of which has $k$ copies with probability $p_{i,k}$; this gives the equation. The conditions constrain $N_k$ only at times $t \ge 0$.

Its consequences have pages of their own: [the population grows exponentially](total-count-eq.md), [the densities](has-deriv-within-at-density.md), [the mean copy number is conserved](moment-one-eq.md), [`dM₂/dt = M₁`](has-deriv-within-at-moment-two.md), [the second moment grows linearly](moment-two-eq.md), [the copy-number variance grows linearly](copy-number-variance-eq.md) and [from one cell with one copy](moment-of-single.md).

## Expansion

Summing the equation over $k$ gives $dN/dt = N$, and for $N(0) > 0$ differentiating $N_k/N$ gives the density equation (use zero densities for the zero solution). With finite initial second moment the variance grows linearly in time, and random segregation is the source of this growth; an equal split would keep every cell at its starting copy number.

## Remarks

The source's claims beyond the statement above. With the moments $M^{(l)}(t) = \sum_i i^l \rho_i(t)$ of the copy-number densities $\rho_i = N_i/N$, Lange et al. report order $t^{l-1}$ for positive-order moments in the one-copy example (Methods, "Moment dynamics for neutral ecDNA copies"). Their separate two-population approximation, in which cells either carry ecDNA or do not, gives $f_+(t) = 2/(2+t)$ for the fraction of cells carrying it, hence inverse-time decay (Methods, "Deterministic two-population model without selection"). The source states both claims without proof.

## Sources

- J. T. Lange, J. C. Rose, C. Y. Chen et al., "The evolutionary dynamics of extrachromosomal DNA in human cancers", *Nature Genetics* 54 (2022), <https://doi.org/10.1038/s41588-022-01177-x> (PMC9534767), Methods subsections "Stochastic simulations of ecDNA population dynamics", "Deterministic two-population model without selection", "Stochastic dynamics of neutral ecDNA" and "Moment dynamics for neutral ecDNA copies".
