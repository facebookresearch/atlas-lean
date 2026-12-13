# Palla-Dudbridge chip heritability from polygenic score associations

Under a polygenic model with null and normal non-null markers, the population correlation between a polygenic score selected by a z-score threshold in a training GWAS and the target trait converges to an explicit ratio of truncated normal moments.

Let $M$ markers $x_1,\dots,x_M$ in the target population be independent with mean $0$ and variance $1$, and independent of the effects and the training data; let the target trait be $y=\sum_j\beta_jx_j+e$ with residual $e$ independent of the markers, effects and training data, $\operatorname{Var}e=1-h^2$, $h^2\in(0,1)$, and $\beta_j=b_j/\sqrt M$ where $(b_j)_{j\ge1}$ are i.i.d., equal to $0$ with probability $\pi_0\in[0,1)$ and $N(0,h^2/(1-\pi_0))$ otherwise; let the training z-scores be $\hat z_j=\sqrt{N_1}\beta_j+\xi_j$ with $(\xi_j)_{j\ge1}$ i.i.d. $N(0,1)$ independent of $(b_j)$, the same sequences being used for every $M$; let $S=\sum_j\hat z_jx_j\mathbb{1}\{|\hat z_j|>z_T\}$ for a fixed $z_T\ge0$, with correlation $0$ when no marker is selected; and let $M\to\infty$ with $N_1/M=\kappa\in(0,\infty)$ fixed.

**Theorem (Palla and Dudbridge, 2015).** Under the hypotheses above, with $\hat z=\sqrt\kappa\,b+\xi$ for $b,\xi$ distributed as $b_1,\xi_1$, the squared population correlation $R_M^2=\operatorname{Cov}(S,y)^2/(\operatorname{Var}S\,\operatorname{Var}y)$, computed over target individuals conditional on the effects and training data (so $\operatorname{Var}y=M^{-1}\sum_jb_j^2+1-h^2$), satisfies almost surely

$$
\lim_{M\to\infty}R_M^2=R^2=\frac{\bigl(\mathbb{E}[b\,\hat z\,\mathbb{1}\{|\hat z|>z_T\}]\bigr)^2}{\mathbb{E}[\hat z^2\,\mathbb{1}\{|\hat z|>z_T\}]}\in[0,h^2].
$$

The proof is the strong law of large numbers for $M^{-1}\sum_jb_j\hat z_j\mathbb{1}\{|\hat z_j|>z_T\}$, $M^{-1}\sum_j\hat z_j^2\mathbb{1}\{|\hat z_j|>z_T\}$ and $M^{-1}\sum_jb_j^2\to h^2$, since $\operatorname{Cov}(S,y)=M^{-1/2}\sum_jb_j\hat z_j\mathbb{1}\{|\hat z_j|>z_T\}$ and $\operatorname{Var}S=\sum_j\hat z_j^2\mathbb{1}\{|\hat z_j|>z_T\}$. Palla and Dudbridge use $R^2$ in an asymptotic approximation $N_2R^2/(1-R^2)$ to the noncentrality of the target association test and estimate $(h^2,\pi_0)$ from several thresholds with a quasi-likelihood; that approximation is not part of this theorem.

## Depends on

None.

## Proof depends on

- [Strong law of large numbers](../../../../Probability/distributions/continuous/continuous-distributions-sampling-identities-and/ae-tendsto-sample-mean.md)
- [Daetwyler–Dudbridge formula](../../genomic-prediction-from-summary-statistics/accuracy-sq-eq-of-s2.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Polygenic model with null and normal non-null markers and a thresholded training score.
2. Population covariance and variance of the score as sums over markers.
3. Almost-sure limit of the squared correlation by the strong law of large numbers.

## Sources

- [L. Palla and F. Dudbridge, *A fast method that uses polygenic scores to estimate the variance explained by genome-wide marker panels and the proportion of variants affecting a trait*, American Journal of Human Genetics 97 (2015), 250-259](https://doi.org/10.1016/j.ajhg.2015.06.005)
