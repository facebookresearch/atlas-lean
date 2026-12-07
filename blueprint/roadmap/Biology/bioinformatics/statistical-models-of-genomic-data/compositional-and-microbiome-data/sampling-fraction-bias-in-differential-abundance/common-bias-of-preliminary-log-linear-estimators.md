# Common bias of preliminary log-linear estimators

Sequencing records log microbial counts as only a sample-specific fraction of the absolute abundance. This page asks what the alternating least squares estimators of log fold changes estimate in expectation, before the sample-specific nuisance is corrected.

**Model.** For samples $i = 1, \dots, n$ with covariates $x_i \in \mathbb{R}^{p}$ (design matrix $X$ with an intercept column and rows $x_i^{\mathsf{T}}$) and taxa $j = 1, \dots, d$, let $o_{ij}$ be the log observed count. Sequencing observes only a sample-specific fraction of the absolute abundance and taxa are detected with taxon-specific efficiency, so

$$o_{ij} = s_i + c_j + b_j^{\mathsf{T}} x_i + e_{ij}, \qquad E(e_{ij}) = 0, \quad \operatorname{Var}(e_{ij}) = \sigma^2_{ij},$$

where the samples are independent: for each taxon $j$ the errors $e_{1j}, \dots, e_{nj}$ are independent, while different taxa of the same sample may be correlated. Here $s_i$ is the log sampling fraction, $c_j$ the log efficiency and $b_j$ the log fold changes in absolute abundance. Centering over samples removes $c_j$: with $\bar{o}_{\cdot j} = \frac{1}{n}\sum_i o_{ij}$, $\bar{s} = \frac{1}{n}\sum_i s_i$ and $\epsilon_{ij} = e_{ij} - \bar{e}_{\cdot j}$ (where $\bar{e}_{\cdot j} = \frac{1}{n}\sum_i e_{ij}$),
$y_{ij} = o_{ij} - \bar{o}_{\cdot j} = \theta_i + \beta_j^{\mathsf{T}} x_i + \epsilon_{ij}$, with $\theta_i = s_i - \bar{s}$ and $\beta_{jk} = b_{jk}$ for $k \ge 1$. Write $y_j = (y_{1j}, \dots, y_{nj})^{\mathsf{T}}$ and $\theta = (\theta_1, \dots, \theta_n)^{\mathsf{T}}$. Here $\beta_j$ is not identifiable without the nuisance $\theta$. $E$ denotes expectation and $I$ the $n \times n$ identity matrix.

**Preliminary estimators.** Alternate $\theta \leftarrow \frac{1}{d} \sum_j (y_j - X\beta_j)$ and $\beta_j \leftarrow (X^{\mathsf{T}}X)^{-1} X^{\mathsf{T}} (y_j - \theta)$ until convergence, giving $\theta^{*}, \beta_j^{*}$.

**Proposition.** With $P = X(X^{\mathsf{T}}X)^{-1}X^{\mathsf{T}}$, $(I - P)\bigl(E(\theta^{*}) - \theta\bigr) = 0$, so $E(\theta^{*}) = \theta - X\delta$ for a single vector $\delta \in \mathbb{R}^{p}$ and
$$E(\beta_j^{*}) = \beta_j + \delta \quad \text{for every taxon } j.$$

## Depends on

- [Unbiasedness of ordinary least squares](../../../../../Probability/linear-models-multivariate/ordinary-least-squares/sampling-properties-of-the-ordinary-least-square/integral-ols-estimator.md)

## Proof depends on

None.

## Expansion

Since $\beta_j^{*}$ is the least squares fit to $y_j - \theta^{*}$, any error in $\theta^{*}$ lying in the column space of $X$ is absorbed identically by every taxon's coefficients. The fixed-point equation $\theta^{*} = (I - P)\theta + P\theta^{*} + \frac{1}{d}\sum_j (I - P) y^{\mathrm{crt}}_j$, where $y^{\mathrm{crt}}_j = y_j - \theta$, shows that only such an error survives in expectation. Unequal sampling fractions are therefore a compositional effect that shifts all log fold changes by the same amount. Without correction, tests of differential abundance are centered away from zero under the null and lose false discovery control.

## Sources

- H. Lin, S. D. Peddada, "Multigroup analysis of compositions of microbiomes with covariate adjustments and repeated measures", Nature Methods 21 (2024), Methods, Algorithm 1 and Eqs. (4)-(7), <https://doi.org/10.1038/s41592-023-02092-7> (PMC10776411).
