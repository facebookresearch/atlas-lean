# PCA eigenvalues approximate mean $F_{ST}$

When a sample comes from $K$ predefined populations, this page asks when the leading eigenvalues of an ordinary PCA of the genotype matrix, computed without population labels, recover the locus-averaged $F_{ST}$, and how large the error is.

**Setting.** A haploid sample of $n$ individuals is genotyped at $L$ biallelic loci, $x_{i\ell} \in \{0,1\}$ counting derived alleles (diploids are treated as two haploids). Each individual belongs to one of $K \ge 2$ predefined populations; population $k$ has $n_k$ sampled individuals, sample fraction $c_k = n_k/n$ and derived-allele frequency $p_{k\ell}$ at locus $\ell$, and $P_\ell = \sum_k c_k p_{k\ell}$ is the pooled frequency. At each locus (dropping the index $\ell$) set

$$H_S = 2\sum_{k=1}^K c_k p_k(1-p_k), \qquad H_T = 2P(1-P), \qquad D_{ST} = H_T - H_S, \qquad F_{ST} = D_{ST}/H_T,$$

and write $E[Q] = \frac1L\sum_{\ell=1}^L Q_\ell$ for the average over loci.

**Decomposition.** The column-centered matrix $Z$ has entries $z_{i\ell} = x_{i\ell} - P_\ell$. For $i$ in population $k$ write $z_{i\ell} = z^{ST}_{i\ell} + z^{S}_{i\ell}$ with

$$z^{ST}_{i\ell} = p_{k\ell} - P_\ell = \sum_{j \ne k} c_j (p_{k\ell} - p_{j\ell}), \qquad z^{S}_{i\ell} = x_{i\ell} - p_{k\ell}.$$

$Z^{ST}$ (between-population matrix) has rank at most $K-1$; $Z^{S}$ is the within-population matrix. The scaled version $Z^{sc}$ divides column $\ell$ of $Z$ by $\sqrt{P_\ell(1-P_\ell)}$. Let $\sigma_k^2(\cdot)$ and $\rho_k^2(\cdot)$ denote the eigenvalues of $MM^{\top}/n$ (squared singular values divided by $n$) for an unscaled or scaled matrix $M$, in decreasing order; the PCA eigenvalues are $\sigma_k^2(Z)$ (unscaled PCA) and $\rho_k^2(Z^{sc})$ (scaled PCA). The residual spectrum follows random-matrix (Marchenko–Pastur) scaling when, as $n$ and $L$ grow with $L/n$ fixed, the leading eigenvalue of $Z^{S}/\sqrt n$ is of order $(1/\sqrt n + 1/\sqrt L)^2$.

**Proposition.** If the separation condition $\sigma_{K-1}^2(Z^{ST}) > \sigma_1^2(Z^{S})$ holds and the residual spectrum follows random-matrix (Marchenko–Pastur) scaling with $L/n$ fixed, then the leading $K-1$ PCA eigenvalues satisfy $|\sigma_k^2(Z)/L - \sigma_k^2(Z^{ST})/L| = O(1/L)$, so $E[F_{ST}] \approx \frac1L\sum_{k<K}\rho_k^2(Z^{sc})$ with error $O(K/L)$.

## Depends on

- [Column-centred genotype matrix](../../f-statistics/coalescence-times-f-statistics-and-pca/centered.md)
- [Mean within-subpopulation heterozygosity](../../f-statistics/patterson-s-f-statistics/het-sub.md)
- [Total heterozygosity of the pooled population](../../f-statistics/patterson-s-f-statistics/het-total.md)

## Proof depends on

- [Real singular value decomposition](../../../../LinearAlgebra/matrix-decompositions/singular-value-decomposition/singular-value-decomposition-theorem/real-singular-value-decomposition.md)
- [Mean $F_{ST}$ from the between-population spectrum](mean-f-st-from-the-between-population-spectrum.md)

## Sources

- O. François, C. Gain, "A spectral theory for Wright's inbreeding coefficients and related quantities", PLoS Genetics (2021), Eqs. (5)–(7) and the paragraph following Eq. (7), <https://doi.org/10.1371/journal.pgen.1009665>, PMCID PMC8320931.
