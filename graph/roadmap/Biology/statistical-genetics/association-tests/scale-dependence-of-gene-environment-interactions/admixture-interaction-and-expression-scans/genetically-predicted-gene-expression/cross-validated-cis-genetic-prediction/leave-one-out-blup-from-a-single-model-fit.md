# Leave-one-out BLUP from a single model fit

For $N = n + 1$ individuals, let $M$ hold fixed variance components $\sigma_g^2 \ge 0$ and
$\sigma_\epsilon^2 > 0$ with a positive semidefinite relatedness matrix $K$, and write
$V = \sigma_g^2 K + \sigma_\epsilon^2 I$ for the marginal covariance. Let $\hat\beta$ be the
generalized least-squares estimate, $\tilde y = y - X\hat\beta$ the covariate residuals, and
$H = \sigma_g^2 K V^{-1}$.

The in-sample genetic BLUP is $y_{\mathrm{BLUP}} = H\tilde y$. The left-out prediction of
individual $k$ is $\sigma_g^2 \sum_{j \ne k} K_{kj} [(V_{-k})^{-1} \tilde y_{-k}]_j$, where
$V_{-k}$ is $V$ without row and column $k$ and $\tilde y_{-k}$ is $\tilde y$ without entry $k$.
For every $k$ and every $y$, $1 - H_{kk} > 0$ and

$$y_{k,\,\mathrm{cvBLUP}} = \frac{y_{k,\,\mathrm{BLUP}} - H_{kk}\,\tilde y_k}{1 - H_{kk}}.$$

In the source's Gaussian linear mixed model with REML estimates, $y = X\beta + Zb + \epsilon$
with Gaussian SNP effects $b$ and noise $\epsilon$, $K = ZZ^{\mathsf T}/M$ for a standardized
genotype matrix $Z$, this is the cross-validated BLUP from a single model fit.

## Remarks

The source's claims beyond the statement above. GBAT (Methods, the sentence introducing
Eq. (2)): "The cvBLUPs can therefore be calculated in linear time as:"

## Expansion

The identity is the mixed-model analogue of the classical leave-one-out shortcut for linear
smoothers, where the deleted residual is the raw residual divided by $1 - H_{kk}$. Its use is
statistical rather than computational: the in-sample $y_{\mathrm{BLUP}}$ is correlated with the
noise $\epsilon$ of the same individual, so testing it against another phenotype measured in the
same samples produces false positives, whereas the cross-validated version is free of that
correlation. Applied to expression data with $Z$ restricted to variants cis to a gene, it gives a
predicted cis-genetic component per gene that can be tested against the expression of every distant
gene, replacing a variant-by-gene scan with a gene-by-gene one and reducing the number of
hypotheses by orders of magnitude.

Statement prerequisites:

- [Best linear unbiased predictor of genetic effects](../../../../../mixed-models-and-correction-for-confounding/bolt-lmm-mixed-model-association/blup.md): $y_{\mathrm{BLUP}} = \hat\sigma_g^2 K \hat V^{-1}(y - X\hat\beta)$
- [Marginal phenotypic covariance matrix](../../../../../mixed-models-and-correction-for-confounding/bolt-lmm-mixed-model-association/v.md): $V = \sigma_g^2 K + \sigma_\epsilon^2 I_N$
- [Generalized least-squares estimator](../../../../../mixed-models-and-correction-for-confounding/bolt-lmm-mixed-model-association/gls.md): the covariate effects $\hat\beta$

Proof prerequisites:

- [BLUP is the conditional expectation](../../../../../../quantitative-genetics/linear-mixed-models-and-blup/cond-exp-mixed-model.md): the left-out prediction is the BLUP from the other $N - 1$ individuals
- [Gaussian conditioning (Schur complement)](../../../../../../../Probability/distributions/continuous/gaussian-conditioning/cond-distrib-multivariate-gaussian.md): the Schur-complement form of that conditional mean

## Sources

- X. Liu, J. A. Mefford, A. Dahl, Y. He, M. Subramaniam, A. Battle, A. L. Price, N. Zaitlen,
  "GBAT: a gene-based association test for robust detection of trans-gene regulation",
  Genome Biology 21 (2020) 211, Methods, Eq. (2),
  <https://doi.org/10.1186/s13059-020-02120-1> (PMC7444084).
- J. Mefford, D. Park, Z. Zheng, A. Ko, M. Ala-Korpela, M. Laakso, P. Pajukanta, J. Yang,
  J. Witte, N. Zaitlen, "Efficient Estimation and Applications of Cross-Validated Genetic
  Predictions to Polygenic Risk Scores and Linear Mixed Models", J. Comput. Biol. 27(4)
  (2020) 599–612, Methods, Eq. (7), <https://doi.org/10.1089/cmb.2019.0325>.
