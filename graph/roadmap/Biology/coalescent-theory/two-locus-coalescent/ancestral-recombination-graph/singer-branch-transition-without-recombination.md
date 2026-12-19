# SINGER branch transition without an existing recombination event

**Definition (Deng, Nielsen and Song, preprint, p. 10, immediately before §4.2).** Let $S_{\ell-1}$ and $S_\ell$ be finite nonempty sets of branch states at consecutive loci $\ell-1$ and $\ell$. Suppose the partial ancestral recombination graph has no recombination event between the loci. Fix a previous joining branch $b\in S_{\ell-1}\cap S_\ell$. Take as given a recombination probability $r(b)\in[0,1]$ and nonnegative real rejoining weights $q(a)$ for $a\in S_\ell$, with $\sum_{a\in S_\ell}q(a)>0$. For each destination branch $b'\in S_\ell$, the transition probability from $b$ to $b'$ is

$$
K(b,b')=(1-r(b))\mathbf{1}_{b=b'}+r(b)\frac{q(b')}{\sum_{a\in S_\ell}q(a)},
$$

where $\mathbf{1}_{b=b'}$ is one if the branches coincide and zero otherwise. The formula mixes the point mass at $b$ with the normalized rejoining weights. The definitions of $r$ and $q$ are deferred to Supplementary §A.1.5.

## Sources

- Y. Deng, R. Nielsen and Y. S. Song, *Robust and accurate Bayesian inference of genome-wide genealogies for hundreds of genomes*, Nat. Genet. 57 (2025), 2124–2135. <https://doi.org/10.1038/s41588-025-02317-9>. Locator: March 16, 2024 preprint, p. 10, branch-transition formula and parameter discussion immediately before §4.2. <https://doi.org/10.1101/2024.03.16.585351>
