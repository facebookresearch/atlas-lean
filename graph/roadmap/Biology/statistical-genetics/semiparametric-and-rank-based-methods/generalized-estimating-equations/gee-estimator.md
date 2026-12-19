# Generalized estimating equations for clustered data

On a probability space, let $Y_i$ for $1\le i\le K$ be independent response vectors of lengths $n_i$, with square-integrable entries. The cluster lengths need not be equal. For fixed covariates $x_{it}\in\mathbb R^p$, an inverse link $h$ and a variance function $v$, let $\mu_{it}(\beta)=h(x_{it}^{\top}\beta)$. At the true parameter $\beta_\star\in\mathbb R^p$ and scale $\phi>0$, the marginal moments satisfy

$$\mathbb E[Y_{it}]=\mu_{it}(\beta_\star),\qquad \operatorname{Var}(Y_{it})=\phi\,v(\mu_{it}(\beta_\star)).$$

The joint distribution within each cluster is not specified by the moment conditions. Fix an outcome and write $y_i$ for its observed response vector. Each working correlation $R_i(\alpha)$ is an $n_i\times n_i$ real matrix with unit diagonal, indexed by $\alpha\in\mathbb R^q$. At a candidate $\beta\in\mathbb R^p$, the estimates $\hat\alpha(\beta)$ and $\hat\phi(\beta)$ are prescribed functions of the complete array of [Pearson residuals](pearson-residuals.md), with entries $(y_{it}-\mu_{it}(\beta))/\sqrt{v(\mu_{it}(\beta))}$.

Call $\beta$ *admissible* when every mean map $\mu_i$ is differentiable at $\beta$, every variance factor $v(\mu_{it}(\beta))$ and the estimate $\hat\phi(\beta)$ are positive, and every $R_i(\hat\alpha(\beta))$ is positive definite. For such $\beta$, write $D_i(\beta)$ for the [Jacobian](../../../../Probability/linear-models-multivariate/panel-data-models/generalized-estimating-equations/mean-jacobian.md) of $\mu_i$, $A_i(\beta)=\operatorname{diag}_t(v(\mu_{it}(\beta)))$, and

$$V_i(\beta)=\hat\phi(\beta)\,A_i(\beta)^{1/2}R_i(\hat\alpha(\beta))A_i(\beta)^{1/2}.$$

The wanted definition specifies a pair consisting of a function $U$ and a solution set. On the admissible domain, the function is the [GEE estimating function](../../../../Probability/linear-models-multivariate/panel-data-models/generalized-estimating-equations/gee-est-fun.md)

$$U(\beta)=\sum_{i=1}^K D_i(\beta)^\top V_i(\beta)^{-1}(y_i-\mu_i(\beta)).$$

The solution set consists of all admissible $\beta$ for which $U(\beta)=0$. It may be empty; no value for $U$ outside the admissible domain or rule for selecting a unique estimator is specified.

At an admissible $\beta$, if $R_i(\hat\alpha(\beta))=I$ for every cluster, the independence quasi-score is

$$U(\beta)_k=\sum_i\sum_t\frac{(D_i(\beta))_{tk}\,[y_{it}-\mu_{it}(\beta)]}{\hat\phi(\beta)\,v(\mu_{it}(\beta))}.$$

If every cluster has size one, the unit diagonal makes each working correlation the $1\times1$ identity, regardless of $\hat\alpha(\beta)$. The score then has one scalar-response term per cluster.

## Sources

- K.-Y. Liang and S. L. Zeger, "Longitudinal data analysis using generalized linear models", Biometrika 73 (1986), 13–22, <https://doi.org/10.1093/biomet/73.1.13>.
