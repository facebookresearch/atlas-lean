# Joint composite likelihood for more than two populations

**Definition (Excoffier et al., Equation (5)).** Let $v>2$ be the number of sampled populations, with positive integer sample sizes $n_1,\ldots,n_v$. A tuple $w=(w_1,\ldots,w_v)$ records the derived-allele count $w_i$ in each population $i$. The joint polymorphic bin set excludes the two tuples that are monomorphic across the combined sample:

$$
W=\left(\prod_{i=1}^{v}\{0,\ldots,n_i\}\right)\setminus\{(0,\ldots,0),(n_1,\ldots,n_v)\}.
$$

Let $L$ be the nonnegative integer number of sequence sites and $S$ the integer number of polymorphic sites, with $0\le S\le L$. The observed bin counts $m_w$ are nonnegative integers with $\sum_{w\in W}m_w=S$. For a candidate demographic parameter vector $\theta$, let $P_0(\theta)\in[0,1]$ be the model probability of no mutation on the genealogy and let $\widehat p_w(\theta)\in[0,1]$ be the simulation-estimated probability of bin $w$ within the polymorphic spectrum. The joint composite likelihood is

$$
\mathrm{CL}_{1,\ldots,v}(\theta)\propto P_0(\theta)^{L-S}\bigl(1-P_0(\theta)\bigr)^S\prod_{w\in W}\widehat p_w(\theta)^{m_w}.
$$

Here $\propto$ denotes proportionality as a function of $\theta$, up to a positive factor depending only on the observed data. A factor with exponent zero is taken to be $1$.

## Depends on

- [Simulation-based composite likelihood of the site frequency spectrum](../../expected-site-frequency-spectrum/simulation-based-sfs-composite-likelihood.md)

## Sources

- L. Excoffier, I. Dupanloup, E. Huerta-Sánchez, V. C. Sousa and M. Foll, Robust demographic inference from genomic and SNP data, PLoS Genet. 9 (2013), e1003905, Methods, “Composite likelihoods,” p. 10, Equations (3)–(5). <https://doi.org/10.1371/journal.pgen.1003905>
