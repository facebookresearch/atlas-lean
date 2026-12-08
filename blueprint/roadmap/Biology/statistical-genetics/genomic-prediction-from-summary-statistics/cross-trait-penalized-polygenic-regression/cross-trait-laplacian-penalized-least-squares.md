# Cross-trait Laplacian-penalized least squares

**Model.** There are $K$ quantitative traits; trait $k$ is measured on $n_k$ independent individuals genotyped at the same $P$ SNPs, with trait $1$ the primary trait to be predicted. For individual $i$ of trait $k$,

$$y_{ki} = \alpha_k + \sum_{j=1}^{P} x_{kij}\beta_{kj} + \epsilon_{ki}, \qquad \epsilon_{ki}\sim N(0,\sigma_k^2),$$

typically with $P > n_k$. In addition, $M$ further traits may be available only as fixed per-SNP summary effect estimates $\hat s_{mj}$.

**Estimator.** With nonnegative adjacency weights $a_{kk'j}$ encoding prior similarity of the effect of SNP $j$ on traits $k$ and $k'$ (and $a_{k(K+m)j}$ for summary-statistic traits), the cross-trait penalized estimate is

$$\hat\beta = \arg\min_{\beta}\ \sum_{k=1}^{K}\frac{1}{2n_k}\sum_{i=1}^{n_k}\Big(y_{ki}-\alpha_k-\sum_{j=1}^{P}x_{kij}\beta_{kj}\Big)^2 + p^{\mathrm{sp}}_{\lambda_1}(\beta) + p^{\mathrm{ctp}}_{\lambda_2}(\beta),$$

where the sparsity penalty is either the Lasso $p^{\mathrm{sp}}_{\lambda_1}(\beta) = \lambda_1\sum_{k,j}|\beta_{kj}|$ or the minimax concave penalty (MCP)

$$p^{\mathrm{sp}}_{\lambda_1,\gamma}(\beta) = \lambda_1\sum_{k,j}\int_0^{|\beta_{kj}|}\Big(1-\frac{x}{\gamma\lambda_1}\Big)_+\,dx ,$$

and the cross-trait penalty is the Laplacian quadratic form

$$p^{\mathrm{ctp}}_{\lambda_2}(\beta) = \frac{\lambda_2}{2}\left[\sum_{\{k,k'\}}\sum_{j=1}^{P}a_{kk'j}\big(\beta_{kj}-\beta_{k'j}\big)^2 + \sum_{k=1}^{K}\sum_{m=1}^{M}\sum_{j=1}^{P}a_{k(K+m)j}\big(\beta_{kj}-\hat s_{mj}\big)^2\right],$$

the first sum running over unordered pairs of distinct individual-level traits.

**Properties.** With $\lambda_2 = 0$ the problem separates into $K$ independent penalized regressions. As $\gamma \to \infty$ the MCP tends to the Lasso. With the Lasso penalty the objective is convex for every $\lambda_1, \lambda_2 \ge 0$. The cross-trait penalty equals $\frac{\lambda_2}{2}\sum_{j=1}^{P} z_j^{\top}\big(\operatorname{diag}(W_j\mathbf{1}) - W_j\big)z_j$, where $z_j = (\beta_{1j},\dots,\beta_{Kj},\hat s_{1j},\dots,\hat s_{Mj})$ and $W_j$ is the symmetric $(K+M)\times(K+M)$ matrix whose entry between distinct individual-level traits $k$ and $k'$ is $a_{kk'j}$, whose entry between individual-level trait $k$ and summary trait $m$ is $a_{k(K+m)j}$, and whose diagonal and summary-to-summary entries are $0$.

## Sources

- W. Chung, J. Chen, C. Turman, S. Lindstrom, Z. Zhu, P.-R. Loh, P. Kraft and L. Liang, "Efficient cross-trait penalized regression increases prediction accuracy in large cohorts using secondary phenotypes", Nature Communications 10 (2019), Methods, "Prediction model", "Sparsity penalty" and "Cross-trait penalty", Eqs. (1)–(3), <https://doi.org/10.1038/s41467-019-08535-0>, PMCID PMC6361917.
