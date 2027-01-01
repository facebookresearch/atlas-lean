# Distance-covariance test for SNP–SNP dependence and epistasis

**Setting.** Each single-nucleotide polymorphism (SNP) has genotype space $\{0,1,2\}$ (number of minor alleles). The Euclidean metric has $d(0,2) = 2d(0,1) = 2d(1,2)$. The **discrete metric** has $d(0,1) = d(1,2) = d(0,2) = 1$ and assumes no genetic model. Premetrics encode inheritance modes: recessive $d(0,1) = 0$, $d(0,2) = d(1,2) = 1$; dominant $d(1,2) = 0$, $d(0,1) = d(0,2) = 1$; heterozygous $d(0,2) = 0$, $d(0,1) = d(1,2) = 1$. Every three-point metric space has strong negative type. For either metric, the distance covariance $\mathrm{dCov}(X,Y)$ vanishes iff $X$ and $Y$ are independent. Its empirical version is $\widehat{\mathrm{dCov}}^2 = n^{-2}\sum_{i,j}\tilde D^X_{ij}\tilde D^Y_{ij}$, where $\tilde D$ is the doubly centered within-sample distance matrix.

**Epistasis test.** Epistasis between SNPs $i$ and $j$ appears as a difference in their dependence structure between cases and controls. In each group one tests $H_0 : \mathrm{dCov}(Z_i,Z_j) = 0$ against $H_1 : \mathrm{dCov}(Z_i,Z_j) \ne 0$, then compares the groups within a large-scale multiple-testing framework.

**Theorem (asymptotic null law).** Let $(X_k,Y_k)_{k\le n}$ be i.i.d. pairs of genotypes in $\{0,1,2\}^2$ with marginal probabilities $p_j = \Pr(X = j)$ and $q_j = \Pr(Y = j)$. If $X$ and $Y$ are independent then, as $n \to \infty$,

$$ n\,\widehat{\mathrm{dCov}}^2(X,Y) \xrightarrow{d} \sum_{a,b\in\{1,2\}}\lambda_a\mu_b\,Z_{ab}^2, \qquad Z_{ab}^2 \overset{\text{iid}}{\sim} \chi^2_1, $$

with the following eigenvalues:

- discrete metric: $\lambda_{1,2} = \dfrac{1 - \sum_j p_j^2}{2} \pm \sqrt{\dfrac{(1 - \sum_j p_j^2)^2}{4} - 3\,p_0p_1p_2}$, and $\mu_{1,2}$ the same expression in $q$;
- Euclidean metric: $\lambda_{1,2} = s_p \pm \sqrt{s_p^2 - 4\,p_0p_1p_2}$ with $s_p = p_0(1-p_0) + p_2(1-p_2)$, and $\mu_{1,2}$ the same expression in $q$.

For finitely supported $X$ and $Y$, each support carrying the discrete metric (Lemma B.1, after Edelmann and Goeman), the null limit is the quadratic form with coefficients $\lambda^X_a\lambda^Y_b$, the products of the nonzero eigenvalues of $L^X_{rs} = p_s\big(\delta_{rs} - p_r - p_s + \sum_i p_i^2\big)$ and of its analogue for $Y$. For the two SNPs, at most four $\chi^2$ terms have nonzero weights. The test uses the weighted-$\chi^2$ law for asymptotic p-values instead of permutations. The source applies the test to a case–control study of schizophrenia.

## Depends on

- [Squared sample distance covariance for two SNPs](../sample-dcov-sq.md)
- [Marginal weights for the SNP distance-covariance test](../weight.md)

## Proof depends on

- The degenerate V-statistic null-limit theorem for a finite-rank kernel.
- The factorization of the leading null kernel into centered distance kernels under independence.
- The spectra of the centered three-point distance operators for the discrete and Euclidean metrics.

## Expansion

The discrete-metric spectral calculation includes the rank bound and the quadratic characteristic factor of the centered distance operator on three genotypes.

## Sources

- Fernando Castro-Prado, Javier Costas, Dominic Edelmann, Wenceslao González-Manteiga and David R. Penas, "Testing for genetic interactions in complex disease with distance correlation", *Biometrical Journal* 68(5) (2026), e70150, <https://doi.org/10.1002/bimj.70150>; arXiv:2012.05285v3, Sections 3.1 and 3.2, Theorems 3.1 and 3.2, Corollary 3.3, and Supporting Information Appendix B (Lemma B.1, after Edelmann and Goeman, and the proof of Theorem 3.1), <https://doi.org/10.48550/arXiv.2012.05285>.
