# Heterogeneity index $I^2$

For real numbers $X_1, \dots, X_k$ (effect estimates) and
$v_1, \dots, v_k$ (their variances), let $Q = \sum_i v_i^{-1} (X_i - \bar X)^2$ be Cochran's
heterogeneity statistic, where $\bar X = \sum_i w_i X_i$ with the inverse-variance weights
$w_i = v_i^{-1} / \sum_l v_l^{-1}$, an inverse or quotient of $0$ being read as $0$. The
heterogeneity index is $I^2 = \max\big(0, (Q - (k - 1))/Q\big)$, the quotient being read as $0$
when $Q = 0$, so that then $I^2 = 0$.

## Sources

- Mägi and Morris (2010), Implementation, "Testing for heterogeneity between studies", which defines $Q$ and $I^2 = (Q - (k - 1))/Q$, citing Huedo-Medina et al. (2006) and Higgins and Thompson (2002) for it. The truncation at $0$ is that of Higgins, Thompson, Deeks and Altman (2003), "Quantifying heterogeneity: a better approach", where $I^2$ is a percentage and "negative values of $I^2$ are put equal to zero"; the value at $Q = 0$ is introduced here.
