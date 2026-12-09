# Stratified enrichment of genetic factor variance

Let a genomic SEM factor model with loadings $\Lambda$ be fitted to the genome-wide genetic covariance matrix of $k$ traits over $M$ SNPs. For a functional annotation $A$ containing $M_A$ of the SNPs, stratified multivariable LD-score regression gives an annotation-specific genetic covariance matrix $S_A$ and its sampling covariance.

Here $k,q,M\in\mathbb N$, with $q$ factors; traits, factors and SNPs are indexed by $\operatorname{Fin}k$, $\operatorname{Fin}q$ and $\operatorname{Fin}M$. Assume $M>0$. The annotation is specified by a binary membership function $\mathrm{cat}$, with $M_A$ the number of SNPs for which $\mathrm{cat}$ is true, and assume $M_A>0$. The genome-wide and annotation inputs $D$ and $D_A$ are represented on common trait scales by symmetric genetic covariance matrices and positive definite sampling covariance matrices of their lower-triangular half-vectorizations, including the diagonal.

Fix a permitted loading pattern and require $\Lambda$ to vanish outside it. Fix a function $\Phi$ from real factor-variance vectors to factor covariance matrices, satisfying $\Phi(v)_{ff}=v_f$ for every vector $v$ and factor $f$. The model covariance for loadings $L$, factor variances $v$ and residual variances $w$ is
$\Sigma(L,v,w)=L\Phi(v)L^\mathsf{T}+\operatorname{diag}(w)$.
For either input, use the generalized weighted least-squares discrepancy
$(\operatorname{vech}S-\operatorname{vech}\Sigma)^\mathsf{T}V^{-1}(\operatorname{vech}S-\operatorname{vech}\Sigma)$,
where $V$ is that input's sampling covariance.

**Procedure.** Fix $\Lambda$ at its genome-wide estimate and re-estimate, within annotation $A$, only the factor variances $\phi_{f,A}$ and the residual genetic variances $\theta_{t,A}$, scaled to be comparable to the genome-wide estimates $\phi_f$ and $\theta_t$.

Assume the supplied genome-wide estimates minimize this discrepancy over all loading matrices satisfying the permitted pattern and all real factor and residual variance vectors. Assume the supplied annotation estimates minimize the annotation discrepancy over all real factor and residual variance vectors with this same $\Lambda$ fixed. The function $\Phi$ prescribes every factor covariance, leaving no additional free covariance parameters. All supplied variances are already expressed in comparable component units; no separate scaling formula or general existence of minimizers is asserted.

**Enrichment.** The requested data are a factor-enrichment vector and a residual-enrichment vector. The enrichment of factor $f$ in $A$ is the ratio of ratios

$$E_{f,A} = \frac{\phi_{f,A}/\phi_f}{M_A/M},$$

and the residual enrichment of trait $t$ is defined in the same way from $\theta_{t,A}$. Division is real division with the convention $x/0=0$. For each factor with $\phi_f>0$, the null value is $1$: $E_{f,A}=1$ exactly when $\phi_{f,A}/\phi_f=M_A/M$, and $E_{f,A}>1$ exactly when the annotation carries a share of the factor's genetic variance larger than its share of SNPs. For each trait with $\theta_t>0$, the same null and excess equivalences hold for its residual enrichment, replacing $\phi$ by $\theta$. These interpretations are asserted under the positive genome-wide component-variance hypotheses.

## Remarks

The source's claims beyond the statement above. A. D. Grotzinger, J. Werme, W. J. Peyrot et al., Nature (2025), Methods, "Stratified genomic SEM": "The factor loadings from these genome-wide estimates are then fixed and the (residual) variances of the factors and disorders are freely estimated within each annotation. These reflect the within-annotation estimates for each variance component that are scaled to be comparable to the genome-wide estimates. This cumulative set of results is used to calculate the enrichment ratio of ratios. The numerator reflects the ratio of the estimate of the factor variance within an annotation over the genome-wide estimate. The denominator is the ratio of SNPs in the annotation over the total number of SNPs examined. Enrichment estimates greater than the null of 1 are therefore observed when an annotation explains a disproportionate level of genetic variance relative to the annotation’s size."

## Expansion

Statement prerequisites:

- [Genomic SEM factor model and SNP heterogeneity test](genomic-sem-factor-model-and-snp-heterogeneity-test.md)
- [Heritability enrichment of a category](../../stratified-ld-score-regression/enrichment.md)

## Sources

- A. D. Grotzinger, J. Werme, W. J. Peyrot et al., "Mapping the genetic landscape across 14 psychiatric disorders", Nature (2025), Methods ("Stratified genomic SEM"), <https://doi.org/10.1038/s41586-025-09820-3>.
