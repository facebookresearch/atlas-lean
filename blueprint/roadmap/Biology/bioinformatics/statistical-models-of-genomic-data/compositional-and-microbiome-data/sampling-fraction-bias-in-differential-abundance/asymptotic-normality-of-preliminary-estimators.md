# Asymptotic normality of preliminary estimators

This page covers the preliminary alternating least squares estimators of log fold changes in microbiome counts with unequal sampling fractions. It describes their large-sample behaviour as the number of samples grows while the number of taxa stays fixed, using a sandwich estimator of their covariance.

**Model.** For samples $i = 1, \dots, n$ with covariates $x_i \in \mathbb{R}^{p}$ (design matrix $X$ with an intercept column and rows $x_i^{\mathsf{T}}$) and taxa $j = 1, \dots, d$, let $o_{ij}$ be the log observed count, with

$$o_{ij} = s_i + c_j + b_j^{\mathsf{T}} x_i + e_{ij}, \qquad E(e_{ij}) = 0, \quad \operatorname{Var}(e_{ij}) = \sigma^2_{ij},$$

where for each taxon $j$ the errors $e_{1j}, \dots, e_{nj}$ are independent, while different taxa of the same sample may be correlated. Here $s_i$ is the log sampling fraction, $c_j$ the log efficiency and $b_j$ the log fold changes in absolute abundance. Centering over samples gives, with $\bar{o}_{\cdot j} = \frac{1}{n}\sum_i o_{ij}$, $\bar{s} = \frac{1}{n}\sum_i s_i$ and $\epsilon_{ij} = e_{ij} - \bar{e}_{\cdot j}$ (where $\bar{e}_{\cdot j} = \frac{1}{n}\sum_i e_{ij}$),
$y_{ij} = o_{ij} - \bar{o}_{\cdot j} = \theta_i + \beta_j^{\mathsf{T}} x_i + \epsilon_{ij}$, with $\theta_i = s_i - \bar{s}$ and $\beta_{jk} = b_{jk}$ for $k \ge 1$. Write $y_j = (y_{1j}, \dots, y_{nj})^{\mathsf{T}}$ and $\theta = (\theta_1, \dots, \theta_n)^{\mathsf{T}}$.

**Preliminary estimators.** Alternate $\theta \leftarrow \frac{1}{d} \sum_j (y_j - X\beta_j)$ and $\beta_j \leftarrow (X^{\mathsf{T}}X)^{-1} X^{\mathsf{T}} (y_j - \theta)$ until convergence, giving $\theta^{*} = (\theta^{*}_1, \dots, \theta^{*}_n)^{\mathsf{T}}$ and $\beta_j^{*}$. Let $\delta \in \mathbb{R}^{p}$ be the common bias, which is the single vector with $E(\theta^{*}) = \theta - X\delta$ and $E(\beta_j^{*}) = \beta_j + \delta$ for every taxon $j$. $N(0, I)$ is the standard normal distribution on $\mathbb{R}^{p}$.

**Proposition.** Under the model above, and under the source's regularity conditions (which it calls "mild" and does not state, citing the literature for them) and independent samples, as $n \to \infty$ with $d$ fixed,
$\hat{\Sigma}_j^{-1/2}\bigl(\beta_j^{*} - (\beta_j + \delta)\bigr) \to N(0, I)$ in distribution with the sandwich estimator
$\hat{\Sigma}_j = (X^{\mathsf{T}}X)^{-1} \sum_i (y_{ij} - \theta^{*}_i - \beta_j^{*\mathsf{T}} x_i)^2 x_i x_i^{\mathsf{T}} (X^{\mathsf{T}}X)^{-1}$, and
$\beta_j^{*} \to \beta_j + \delta$ in probability.

## Depends on

- [Common bias of preliminary log-linear estimators](common-bias-of-preliminary-log-linear-estimators.md)

## Proof depends on

- [Common bias of preliminary log-linear estimators](common-bias-of-preliminary-log-linear-estimators.md)

## Sources

- H. Lin, S. D. Peddada, "Multigroup analysis of compositions of microbiomes with covariate adjustments and repeated measures", Nature Methods 21 (2024), Methods, Eqs. (8)-(12), <https://doi.org/10.1038/s41592-023-02092-7> (PMC10776411).
