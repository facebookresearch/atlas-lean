# Pairwise product of spectrum composite likelihoods

**Definition (Excoffier et al., Equations (4) and (7)).** Let $v>4$ be the number of sampled populations, with positive integer sample sizes $n_1,\ldots,n_v$, and let $\theta$ be a candidate demographic parameter vector. For a pair $1\le i<j\le v$, a bin $(a,b)$ records the derived-allele counts in populations $i$ and $j$, respectively. The pair's polymorphic bin set is

$$
W_{ij}=\bigl(\{0,\ldots,n_i\}\times\{0,\ldots,n_j\}\bigr)\setminus\{(0,0),(n_i,n_j)\}.
$$

Let $L$ be the nonnegative integer number of sequence sites, $m^{ij}_{ab}$ the nonnegative integer observed count in bin $(a,b)$, and $S_{ij}=\sum_{(a,b)\in W_{ij}}m^{ij}_{ab}\le L$ the number of sites polymorphic within the pair. Let $P_{0,ij}(\theta)\in[0,1]$ be the model probability of no mutation on the pair's genealogy, and let $\widehat p^{ij}_{ab}(\theta)\in[0,1]$ be the simulation-estimated probability of bin $(a,b)$ within the pair's polymorphic spectrum. The two-population composite likelihood is

$$
\mathrm{CL}_{ij}(\theta)\propto P_{0,ij}(\theta)^{L-S_{ij}}\bigl(1-P_{0,ij}(\theta)\bigr)^{S_{ij}}\prod_{(a,b)\in W_{ij}}\bigl(\widehat p^{ij}_{ab}(\theta)\bigr)^{m^{ij}_{ab}}.
$$

The pairwise-product criterion uses one factor for every unordered pair of distinct populations:

$$
\mathrm{C2L}_{1,\ldots,v}(\theta)\propto\prod_{1\le i<j\le v}\mathrm{CL}_{ij}(\theta).
$$

In both formulas, $\propto$ denotes proportionality as a function of $\theta$, up to a positive factor depending only on the observed data. A factor with exponent zero is taken to be $1$.

## Depends on

- [Simulation-based composite likelihood of the site frequency spectrum](../../expected-site-frequency-spectrum/simulation-based-sfs-composite-likelihood.md)

## Sources

- L. Excoffier, I. Dupanloup, E. Huerta-Sánchez, V. C. Sousa and M. Foll, Robust demographic inference from genomic and SNP data, PLoS Genet. 9 (2013), e1003905, Methods, “Composite likelihoods,” p. 10, Equations (4) and (7). <https://doi.org/10.1371/journal.pgen.1003905>
