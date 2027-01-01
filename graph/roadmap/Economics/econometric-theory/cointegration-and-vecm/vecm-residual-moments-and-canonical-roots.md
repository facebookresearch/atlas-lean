# Residual moments and canonical roots of a VECM

Let $p \ge 2$, $k \ge 1$ and $T \ge 1$ be integers. For a series $X_t \in \mathbb R^p$ with given initial values $X_{1-k},\ldots,X_0$, write $\Delta X_t=X_t-X_{t-1}$. The Gaussian vector error-correction model without deterministic terms is

$$
\Delta X_t=\Pi X_{t-1}+\sum_{j=1}^{k-1}\Gamma_j\Delta X_{t-j}+\varepsilon_t,
\qquad 1\le t\le T,
$$

where $\Pi,\Gamma_j$ are real $p\times p$ matrices and the innovations $\varepsilon_t$ are independent with common law $\mathcal N(0,\Sigma)$ for a positive definite covariance matrix $\Sigma$.

Write $Z_t$ for the column of stacked lagged differences $\Delta X_{t-1},\ldots,\Delta X_{t-k+1}$. Let $R_{0t}$ and $R_{1t}$ be the residual vectors from projecting each coordinate of $\Delta X_t$ and $X_{t-1}$, respectively, onto the span in $\mathbb R^T$ of the coordinate series of $Z_t$. The projection is orthogonal and includes no intercept. For $k=1$ it is zero. The residual product moments are

$$
S_{ij}=T^{-1}\sum_{t=1}^T R_{it}R_{jt}^{\top},\qquad i,j\in\{0,1\}.
$$

For positive definite $S_{00}$ and $S_{11}$, the **canonical roots** $\hat\lambda_1\ge\cdots\ge\hat\lambda_p$ are the squared sample canonical correlations of the two residual series, using uncentred moments: the roots with multiplicities of

$$
\det(\lambda S_{11}-S_{10}S_{00}^{-1}S_{01})=0.
$$

## Depends on

- [Vector error-correction model](granger-representation-theorem-vecm.md)
- [Multivariate Gaussian density](../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/multivariate-normal-distribution/gaussian-density/multivariate-gaussian-pdfreal.md)

## Proof depends on

None.

## Sources

- [Søren Johansen, *Estimation and Hypothesis Testing of Cointegration Vectors in Gaussian Vector Autoregressive Models*, Econometrica 59 (1991), §2][johansen1991estimation] (not read; unverified).

[johansen1991estimation]: https://doi.org/10.2307/2938278
