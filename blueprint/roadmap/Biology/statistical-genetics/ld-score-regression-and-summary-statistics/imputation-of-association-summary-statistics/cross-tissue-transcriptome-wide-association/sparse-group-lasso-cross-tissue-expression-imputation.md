# Sparse group-lasso cross-tissue expression imputation

**Model.** Fix a gene and $M$ cis-SNPs. For tissues $i = 1, \dots, P$ let $Y_i \in \mathbb{R}^{N_i}$ be the covariate-adjusted expression levels of the $N_i$ individuals with that tissue sampled, and $X_i \in \mathbb{R}^{N_i \times M}$ their centered genotypes (different tissues may come from overlapping, incomplete subsets of the same donors). Expression follows the multi-tissue linear model

$$Y_i = X_i B_{\cdot i} + \varepsilon_i, \qquad i = 1, \dots, P,$$

with an unknown effect matrix $B \in \mathbb{R}^{M \times P}$ whose column $B_{\cdot i}$ holds the SNP effects in tissue $i$ and whose row $B_{j \cdot}$ holds the effects of SNP $j$ across tissues.

**Estimator.** For tuning parameters $\lambda_1, \lambda_2$,

$$\hat B = \arg\min_{B} \sum_{i=1}^{P} \frac{1}{2N_i}\big\|Y_i - X_i B_{\cdot i}\big\|_2^2 + \lambda_1 \sum_{i=1}^{P} \frac{1}{N_i}\big\|B_{\cdot i}\big\|_1 + \lambda_2 \sum_{j=1}^{M} \big\|B_{j \cdot}\big\|_2 .$$

The page assumes $\lambda_1, \lambda_2 \ge 0$. The imputed expression of a new genotype vector $x$ in tissue $i$ is $x^\top \hat B_{\cdot i}$.

## Remarks

**The source's version.** Hu et al., Online Methods, "Penalized regression model for cross-tissue expression imputation": "We use the $l_1$ penalty to select predictive variables and impose shrinkage in effect size estimation. The penalty on each tissue is set adaptively based on the sample sizes, which reflects the idea that models for tissues with a larger sample size are more robust to overfitting and therefore are penalized less." On the group-lasso term: "By imposing this joint penalty across tissues, UTMOST encourages eQTLs shared across tissues but still keeps tissue-specific eQTLs with strong effects." On tuning: "Tuning parameters $\lambda_1$ and $\lambda_2$ control the within-tissue and cross-tissue sparsity, respectively. They are selected through cross-validation."

The source leaves the nonnegativity of $\lambda_1, \lambda_2$ implicit in its penalty terms.

## Sources

- Y. Hu, M. Li, Q. Lu, H. Weng et al., "A statistical framework for cross-tissue transcriptome-wide association analysis", Nature Genetics 51 (2019), 568–576, Online Methods ("Penalized regression model for cross-tissue expression imputation"), <https://doi.org/10.1038/s41588-019-0345-7>, PMCID PMC6788740.
