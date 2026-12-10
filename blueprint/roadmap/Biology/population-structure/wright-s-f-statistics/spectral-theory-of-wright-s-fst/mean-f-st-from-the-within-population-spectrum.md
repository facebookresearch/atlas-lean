# Mean $F_{ST}$ from the within-population spectrum

For a sample split into $K$ predefined populations, this page restates the locus-averaged $F_{ST}$ and $D_{ST}$ through the within-population (residual) part of the centred genotype matrix instead of its between-population part.

**Setting.** A haploid sample of $n$ individuals is genotyped at $L$ biallelic loci, $x_{i\ell} \in \{0,1\}$ counting derived alleles (diploids are treated as two haploids). Each individual belongs to one of $K \ge 2$ predefined populations; population $k$ has $n_k$ sampled individuals, sample fraction $c_k = n_k/n$ and derived-allele frequency $p_{k\ell}$ at locus $\ell$, and $P_\ell = \sum_k c_k p_{k\ell}$ is the pooled frequency. At each locus (dropping the index $\ell$) set

$$H_S = 2\sum_{k=1}^K c_k p_k(1-p_k), \qquad H_T = 2P(1-P), \qquad D_{ST} = H_T - H_S, \qquad F_{ST} = D_{ST}/H_T,$$

and write $E[Q] = \frac1L\sum_{\ell=1}^L Q_\ell$ for the average over loci.

**Decomposition.** The column-centered matrix $Z$ has entries $z_{i\ell} = x_{i\ell} - P_\ell$. For $i$ in population $k$ write $z_{i\ell} = z^{ST}_{i\ell} + z^{S}_{i\ell}$ with

$$z^{ST}_{i\ell} = p_{k\ell} - P_\ell = \sum_{j \ne k} c_j (p_{k\ell} - p_{j\ell}), \qquad z^{S}_{i\ell} = x_{i\ell} - p_{k\ell}.$$

$Z^{ST}$ (between-population matrix) has rank at most $K-1$; $Z^{S}$ is the within-population matrix. The scaled version $Z^{S,sc}$ divides column $\ell$ of $Z^{S}$ by $\sqrt{P_\ell(1-P_\ell)}$. For a matrix $M$, $\|M\|^2$ is its squared Hilbert–Schmidt norm, the sum of the squares of its entries. Let $\sigma_j^2(\cdot)$ and $\rho_j^2(\cdot)$ denote the eigenvalues of $MM^{\top}/n$ (squared singular values divided by $n$) for an unscaled or scaled matrix $M$, in decreasing order.

**Proposition.** Because $\|Z\|^2 = \|Z^{ST}\|^2 + \|Z^{S}\|^2$ (Hilbert–Schmidt norms), for $K \ge 2$

$$E[F_{ST}] = 1 - \frac1L\sum_{j=1}^{n-K}\rho_j^2(Z^{S,sc}), \qquad E[D_{ST}] = E[H_T] - \frac2L\sum_{j=1}^{n-K}\sigma_j^2(Z^{S}).$$

## Depends on

- [Column-centred genotype matrix](../../f-statistics/coalescence-times-f-statistics-and-pca/centered.md)
- [Mean within-subpopulation heterozygosity](../../f-statistics/patterson-s-f-statistics/het-sub.md)
- [Total heterozygosity of the pooled population](../../f-statistics/patterson-s-f-statistics/het-total.md)

## Proof depends on

- [Real singular value decomposition](../../../../LinearAlgebra/matrix-decompositions/singular-value-decomposition/singular-value-decomposition-theorem/real-singular-value-decomposition.md)
- [Mean $F_{ST}$ from the between-population spectrum](mean-f-st-from-the-between-population-spectrum.md)

## Expansion

The within-population columns have zero mean inside each population, so they are orthogonal to the population-constant between-population columns, giving the Pythagorean identity and the corollary.

## Sources

- O. François, C. Gain, "A spectral theory for Wright's inbreeding coefficients and related quantities", PLoS Genetics (2021), Corollary, Eqs. (3)–(4), <https://doi.org/10.1371/journal.pgen.1009665>, PMCID PMC8320931.
