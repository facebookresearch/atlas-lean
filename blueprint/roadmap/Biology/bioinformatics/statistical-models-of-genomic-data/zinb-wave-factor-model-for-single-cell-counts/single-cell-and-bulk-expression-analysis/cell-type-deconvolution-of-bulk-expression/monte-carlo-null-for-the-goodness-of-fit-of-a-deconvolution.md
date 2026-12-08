# Monte Carlo null for the goodness of fit of a deconvolution

Let $B \in \mathbb{R}^{c \times g}$ be a signature matrix on $g$ marker genes, let $m$ be a bulk
mixture profile restricted to those genes, taken from a parent profile $M$ on the whole transcriptome,
and let $\hat f(m)$ be the estimated cell-type fractions returned by
[nu-support vector regression deconvolution](nu-support-vector-regression-deconvolution-of-cell-type-fractions.md).
The goodness-of-fit statistic is the Pearson correlation

$$R = \operatorname{corr}\bigl(m,\ \hat f(m) \times B\bigr)$$

between the mixture and its reconstruction. It is defined only when the deconvolution returns fractions and both $m$ and $\hat f(m) \times B$ are nonconstant across the $g$ genes; otherwise the sample receives no goodness-of-fit statistic. To test the null hypothesis that none of the $c$ cell
types of $B$ is present in the mixture, draw for $i = 1, \dots, I$ a random mixture $m_i^*$ of the same
length $g$ by sampling $g$ expression values at random from $M$, rerun the deconvolution to get
$\hat f(m_i^*)$, and record

$$R_i^* = \operatorname{corr}\bigl(m_i^*,\ \hat f(m_i^*) \times B\bigr).$$

(each $R_i^*$ is defined under the same nonconstancy conditions, and when $R$ or some $R_i^*$ is undefined there is no $P$ value). The empirical $P$ value of the deconvolution is the proportion of the null correlations
$R_1^*, \dots, R_I^*$ that are at least as large as the observed $R$ ($I = 500$ in the original work).

## Expansion

Statement prerequisites:

- [Nu-support vector regression deconvolution of cell-type fractions](nu-support-vector-regression-deconvolution-of-cell-type-fractions.md)

## Sources

- A. M. Newman, C. L. Liu, M. R. Green, A. J. Gentles, W. Feng, Y. Xu, C. D. Hoang, M. Diehn,
  A. A. Alizadeh, "Robust enumeration of cell subsets from tissue expression profiles", Nature
  Methods 12 (2015) 453-457, Online Methods, "P-value estimation",
  <https://doi.org/10.1038/nmeth.3337> (PMC4739640).
