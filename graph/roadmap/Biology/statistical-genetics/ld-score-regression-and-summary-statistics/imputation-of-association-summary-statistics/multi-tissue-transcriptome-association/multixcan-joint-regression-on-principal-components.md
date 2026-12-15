# MultiXcan joint regression on principal components of predicted expression

Let $n, p \ge 0$ be integers, $T$ a real $n \times p$ matrix and $y \in \mathbb R^n$. In MultiXcan, for one gene, the column $t_j$ of $T$ is the standardized predicted expression of the gene in tissue $j = 1, \dots, p$ for $n$ individuals, and $y$ is the phenotype.

Let $\lambda_1, \dots, \lambda_p$ be the eigenvalues of $T^\top T$ and $v_1, \dots, v_p$ a fixed orthonormal basis of $\mathbb R^p$ of corresponding eigenvectors, so that $T^\top T = \sum_i \lambda_i v_i v_i^\top$. Component $i$ is **retained** when $\lambda_j < 30\lambda_i$ for every $j$, that is, when $\lambda_i > 0$ and $\lambda_{\max}/\lambda_i < 30$, with $\lambda_{\max}$ the largest eigenvalue. Let $R$ be the set of retained components, $k$ its size, and $s_i = T v_i$ the principal-component score of component $i$.

MultiXcan compares the regression of $y$ on an intercept and the retained scores with the intercept-only regression. Let $X$ be the $n \times (k + 1)$ design whose columns are the vector $\mathbf 1$ of ones and the scores $s_i$, $i \in R$, and $X_0 = \mathbf 1$ the $n \times 1$ design of the intercept-only model. For a design $Z$, let $\mathrm{RSS}(Z) = \|y - Z\hat\beta_Z\|^2$, where $\hat\beta_Z = (Z^\top Z)^{-1} Z^\top y$, with $(Z^\top Z)^{-1}$ read as $0$ when $Z^\top Z$ is singular. The **MultiXcan $F$ statistic** is

$$F = \frac{(\mathrm{RSS}(X_0) - \mathrm{RSS}(X))/k}{\mathrm{RSS}(X)/(n - k - 1)},$$

where $n - k - 1$ is read as $0$ when $n \le k + 1$, and a quotient by $0$ is read as $0$.

## Sources

- A. N. Barbeira, M. Pividori, J. Zheng et al., "Integrating predicted transcriptome from multiple tissues improves association detection", PLoS Genetics 15 (2019), e1007889, Results ("MultiXcan combines information across tissues using multivariate regression", Equation (1): the regression with an intercept, and an $F$-test of its joint significance) and Materials and Methods ("MultiXcan": Equation (2), the condition-number threshold $30$ on the eigenvalues of $T^\top T$, and the $F$-test of the joint fit), <https://doi.org/10.1371/journal.pgen.1007889>, PMCID PMC6358100. These are stated there for standardized predicted expression and, in Equation (2), a centered phenotype; the statement for every real matrix $T$ and every $y \in \mathbb R^n$, the degrees of freedom $k$ and $n - k - 1$, and the conventions are made explicit here.
