# Centralized concordance index

Let $G \in \mathbb{R}^{n \times N}$, with $n \ge 2$ rows and $N \ge 3$ samples, have rows $g_1, \dots, g_n$, the expression profiles of a candidate co-expression module, no row being constant. Let $\hat G$ be obtained by centring each row by its own mean, $g_i^c = g_i - \bar g_i \mathbf{1}^{\mathsf T}$, and scaling it to unit Euclidean norm, $\hat g_i = g_i^c / \|g_i^c\|$. With $\hat S_{11}$ the largest singular value of $\hat G$, the **centralized concordance index** is

$$\mathrm{CCI} = \frac{\hat S_{11}^2}{n}.$$

## Related topics

- [Raw rank le two](../../../../../Probability/linear-models-multivariate/principal-component-analysis/raw-rank-le-two.md) and [Raw top two ratio](../../../../../Probability/linear-models-multivariate/principal-component-analysis/raw-top-two-ratio.md): if the Pearson correlation $\rho(g_i, g_j)$ of every pair of rows has $|\rho(g_i, g_j)| = 1$, then $\operatorname{rank} G \le 2$, and the two leading squared singular values of $G$ exhaust $\|G\|_F^2$.
- [Gram eq pearson](../../../../../Probability/linear-models-multivariate/principal-component-analysis/gram-eq-pearson.md) and [Frob Sq standardized](../../../../../Probability/linear-models-multivariate/principal-component-analysis/frob-sq-standardized.md): $\hat g_i \hat g_j^{\mathsf T} = \rho(g_i, g_j)$ for all $i, j$, and $\|\hat G\|_F^2 = n$.
- [Perfect iff signed](../../../../../Probability/linear-models-multivariate/principal-component-analysis/perfect-iff-signed.md) and [Signed iff rank](../../../../../Probability/linear-models-multivariate/principal-component-analysis/signed-iff-rank.md): every pair of rows has $|\rho| = 1$ exactly when the rows of $\hat G$ are signed copies of one row, which happens exactly when $\operatorname{rank} \hat G = 1$.
- [Cci bounds](../../../../../Probability/linear-models-multivariate/principal-component-analysis/cci-bounds.md) and [Cci eq one iff perfect](../../../../../Probability/linear-models-multivariate/principal-component-analysis/cci-eq-one-iff-perfect.md): $0 < \mathrm{CCI} \le 1$, with $\mathrm{CCI} = 1$ exactly when every pair of rows has $|\rho| = 1$.
- [Cci eq gram](../../../../../Probability/linear-models-multivariate/principal-component-analysis/cci-eq-gram.md) and [Cci eq variance Explained](../../../../../Probability/linear-models-multivariate/principal-component-analysis/cci-eq-variance-explained.md): $n \cdot \mathrm{CCI}$ is the largest eigenvalue of $\hat G \hat G^{\mathsf T}$, and CCI is the share of variance explained by the first principal component of $\hat G^{\mathsf T}$.

## Sources

- Z. Han, J. Zhang, G. Sun, G. Liu and K. Huang, "A matrix rank based concordance index for evaluating and detecting conditional specific co-expressed gene modules", BMC Genomics (2016), Methods, Eqs. (1)–(11) and the definition of CCI that follows them, <https://doi.org/10.1186/s12864-016-2912-y>, PMCID PMC5001231.
