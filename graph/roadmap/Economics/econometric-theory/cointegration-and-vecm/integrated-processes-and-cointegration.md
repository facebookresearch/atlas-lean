# Integrated vector processes and Engle–Granger cointegration

A vector time series $X_t \in \mathbb{R}^p$ whose components are integrated of order one ($I(1)$) is cointegrated if there exists a nonzero linear combination $\beta^\top X_t$ that is stationary ($I(0)$), representing a long-run equilibrium relation.

Let $\{X_t\}_{t \ge 0}$ be a real $\mathbb{R}^p$-valued stochastic process ($p \ge 2$) and let $\Delta X_t = X_t - X_{t-1}$ be its first difference.

- A process $\{Y_t\}$ is **integrated of order zero**, written $Y_t \sim I(0)$, if it admits a covariance-stationary linear moving-average representation $Y_t = \mu + \sum_{j=0}^{\infty} \Psi_j \varepsilon_{t-j}$ with i.i.d. mean-zero finite-covariance innovations $\varepsilon_t$, $\sum_{j=0}^{\infty} j \|\Psi_j\| < \infty$, and nonzero long-run impact $\Psi(1) = \sum_{j=0}^{\infty} \Psi_j \neq 0$.
- A process $\{X_t\}$ is **integrated of order one**, written $X_t \sim I(1)$, if $X_t$ is nonstationary while its first difference satisfies $\Delta X_t \sim I(0)$ with $\Psi(1) \neq 0$.
- An $I(1)$ vector process $\{X_t\}$ is **cointegrated of order $(1, 1)$** (Engle–Granger 1987) if there exists a nonzero vector $\beta \in \mathbb{R}^p \setminus \{0\}$ such that $\beta^\top X_t$ is $I(0)$ (stationary). The dimension $r \in \{1, \dots, p - 1\}$ of the linear subspace spanned by all cointegrating vectors is the **cointegrating rank**, and any $p \times r$ matrix $\beta$ whose columns form a basis of that subspace is a **cointegrating matrix**.

## Depends on

None.

## Proof depends on

None.

## Sources

- Robert F. Engle and C. W. J. Granger, "Co-Integration and Error Correction: Representation, Estimation, and Testing", *Econometrica* 55(2):251–276, 1987, [doi:10.2307/1913236](https://doi.org/10.2307/1913236), Section 2 (Definitions, pp. 252–254).
- Søren Johansen, "Estimation and Hypothesis Testing of Cointegration Vectors in Gaussian Vector Autoregressive Models", *Econometrica* 59(6):1551–1580, 1991, [doi:10.2307/2938278](https://doi.org/10.2307/2938278), Section 2 (pp. 1552–1554).
