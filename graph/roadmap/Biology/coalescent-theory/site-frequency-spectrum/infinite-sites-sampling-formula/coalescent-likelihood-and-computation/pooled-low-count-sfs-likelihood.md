# Pooling low-count bins in the joint spectrum likelihood

**Definition (Excoffier et al., Equation (6)).** Let $v>2$ be the number of sampled populations, with positive integer sample sizes $n_1,\ldots,n_v$. A tuple $w=(w_1,\ldots,w_v)$ records the derived-allele count in each population. The joint polymorphic bin set is

$$
W=\left(\prod_{i=1}^{v}\{0,\ldots,n_i\}\right)\setminus\{(0,\ldots,0),(n_1,\ldots,n_v)\}.
$$

Let $m_w$ be the nonnegative integer observed count in bin $w$, $L$ the nonnegative integer number of sequence sites, and $S=\sum_{w\in W}m_w\le L$ the total number of polymorphic sites. For a candidate demographic parameter vector $\theta$, let $\widehat p_w(\theta)\in[0,1]$ be the simulation-estimated probability of bin $w$ within the polymorphic spectrum and $P_0(\theta)\in[0,1]$ the model probability of no mutation on the genealogy. Fix a real count threshold $\varepsilon>1$. Retain the bins in $H=\{w\in W:m_w\ge\varepsilon\}$ individually and pool the bins in $B=\{w\in W:1<m_w<\varepsilon\}$. The strict lower bound in Equation (6) leaves bins with $m_w\le 1$ out of both bin factors without changing the total $S$.

$$
\mathrm{CL}_{\mathrm{pool}}(\theta)\propto P_0(\theta)^{L-S}\bigl(1-P_0(\theta)\bigr)^S\left(\prod_{w\in H}\widehat p_w(\theta)^{m_w}\right)\left(\sum_{w\in B}\widehat p_w(\theta)\right)^{\sum_{w\in B}m_w}.
$$

The pooled factor is $1$ if $B=\varnothing$. An empty product is $1$, and a factor with exponent zero is taken to be $1$. For fixed observations and threshold, $\propto$ denotes proportionality up to a positive factor independent of $\theta$.

## Depends on

- [Joint composite likelihood for more than two populations](joint-sfs-composite-likelihood.md)

## Sources

- L. Excoffier, I. Dupanloup, E. Huerta-Sánchez, V. C. Sousa and M. Foll, Robust demographic inference from genomic and SNP data, PLoS Genet. 9 (2013), e1003905, Methods, “Composite likelihoods,” p. 10, Equation (6). <https://doi.org/10.1371/journal.pgen.1003905>
