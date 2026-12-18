# The copying conditionals for PAC-A

Fix $n\ge 2$ sampled haplotypes at $\ell\ge 1$ biallelic sites, with haplotype space $\mathcal H=\{0,1\}^{\ell}$. For the first haplotype choose a law $q_0$ independent of the recombination parameters, for instance the uniform law. For $1\le k<n$, hold the panel $h_1,\ldots,h_k$ fixed. Write $h_{i,j}$ for the allele of haplotype $i$ at site $j$.

To draw the next haplotype $a$ under the Appendix A conditional $\widehat\pi_A$, start a Markov chain $X_1,\ldots,X_\ell$ uniformly on the $k$ panel indices. For $1\le j<\ell$ let $R_j=\rho_j d_j\ge 0$, where $d_j$ is the distance to the next site and $\rho_j$ is the scaled recombination rate per unit distance. Set $r_{k,j}=1-\exp(-R_j/k)$. For $1\le i,i'\le k$ the transition is

$$
\Pr(X_{j+1}=i'\mid X_j=i)=(1-r_{k,j})\mathbf 1_{i=i'}+\frac{r_{k,j}}{k}.
$$

Here $\mathbf 1_{i=i'}$ is one for equal indices and zero otherwise. A fresh uniform draw can select the same index. With one site there is no transition.

Given the path, draw the target alleles independently. At site $j$ copy $h_{X_j,j}$ with probability $1-\varepsilon_k$ and take the other allele with probability $\varepsilon_k$, where

$$
\widetilde\theta=\left(\sum_{b=1}^{n-1}\frac1b\right)^{-1},\qquad
\varepsilon_k=\frac{\widetilde\theta}{2(k+\widetilde\theta)}.
$$

The PAC-A factor $q_k(a\mid h_1,\ldots,h_k)$ is the marginal probability of $a$, summing over paths of panel indices, not over panel columns. The same $\widetilde\theta$ is used for every panel size. For $n=1$ only $q_0$ is needed, without the harmonic sum.

## Depends on

- [Ordered haplotype likelihood from approximate conditionals](ordered-pac-likelihood.md)
- [Uniform distribution on a finite set](../../../Probability/distributions/discrete/discrete-uniform-distribution/uniform-fintype.md)
- [Reference panel and target allele at each site](obs-2.md)
- [Copying transition](trans.md)
- [Copying emission](emit.md)

## Proof depends on

- [The initial weights sum to one](init-sum.md) for the nonempty panel of size $k$.
- [Each transition row sums to one](trans-row-sum.md), applied separately at each gap with switch probability $r_{k,j}$.
- [The emissions sum to one over the target allele](emit-sum-bool.md) for each fixed panel column and copying index.

## Sources

- N. Li and M. Stephens, [*Modeling Linkage Disequilibrium and Identifying Recombination Hotspots Using Single-Nucleotide Polymorphism Data*](https://stephenslab.uchicago.edu/assets/papers/Li2003.pdf), *Genetics* **165** (2003), 2213–2233, Appendix A, pp. 2231–2232, equations (A1)–(A6) and the paragraph preceding (A1).
