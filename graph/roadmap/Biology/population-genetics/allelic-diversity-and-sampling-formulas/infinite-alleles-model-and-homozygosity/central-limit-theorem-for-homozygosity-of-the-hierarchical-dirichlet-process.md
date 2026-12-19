# Central limit theorem for the homozygosity of the hierarchical Dirichlet process

**Setting.** For $\alpha, \beta > 0$, let $\mathbf V = (V_0, V_1, \dots)$ have the GEM($\alpha$) stick-breaking law, and given $\mathbf V$ let $W_n \sim \mathrm{Beta}\bigl(\beta V_n, \beta(1 - \sum_{k \le n} V_k)\bigr)$ independently and $Z_n = W_n\prod_{k<n}(1 - W_k)$; the law of $\mathbf Z = (Z_0, Z_1, \dots)$ is the [law of the weights of one group of the hierarchical Dirichlet process](../../../../Probability/bayesian-statistics/hierarchical-dirichlet-process/hdp-weight-measure.md) with level-one concentration $\alpha$ and level-two concentration $\beta$. For $m \ge 2$ write $H_m(\alpha, \beta) = \sum_n Z_n^m$ for its $m$th order [homozygosity](homozygosity.md), let ${m \brack j}$ be the unsigned Stirling numbers of the first kind, and put

$$f(\beta; m, r) = \beta^{1-m}\sum_{j=1}^m {m \brack j}\,\Gamma(j)\,r^{1-j}$$

([scale](hdp-homozygosity-scale.md)) and

$$\sigma_c^2 = \frac{\sum_{j=1}^{2m} {2m \brack j}\Gamma(j)c^{1-j} - \sum_{1 \le i, j \le m} {m \brack i}{m \brack j}\Gamma(i+1)\Gamma(j+1)c^{1-i-j}}{\left(\sum_{j=1}^m {m \brack j}\Gamma(j)c^{1-j}\right)^2} - m^2$$

([variance](hdp-homozygosity-variance.md)).

**Theorem.** Let $m \ge 2$ and $c > 0$, and let $\alpha_k, \beta_k > 0$ with $\alpha_k \to \infty$, $\beta_k \to \infty$ and $\alpha_k/\beta_k \to c$ as $k \to \infty$. Then

$$\sqrt{\beta_k}\;\frac{H_m(\alpha_k, \beta_k) - f(\beta_k; m, \alpha_k/\beta_k)}{f(\beta_k; m, c)} \xrightarrow{D} N(0, \sigma_c^2),$$

where $N(0, \sigma_c^2)$ is read as the point mass at $0$ if $\sigma_c^2 < 0$.

## Sources

- Shui Feng and J. E. Paguyo, "Central limit theorems associated with the hierarchical Dirichlet process", Stoch. Process. Appl. 190 (2025), 104767, <https://doi.org/10.1016/j.spa.2025.104767>. Numbering follows the arXiv version, arXiv:2404.16034 (2024): Theorem 1.1 (the statement above), <https://doi.org/10.48550/arXiv.2404.16034>.
