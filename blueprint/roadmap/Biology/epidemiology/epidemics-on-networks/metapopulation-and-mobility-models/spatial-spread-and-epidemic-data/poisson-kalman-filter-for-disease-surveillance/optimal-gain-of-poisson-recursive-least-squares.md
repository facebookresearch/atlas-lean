# Optimal gain of Poisson recursive least squares

This page concerns recursive least-squares estimation of a constant state from repeated Poisson count observations. It asks which gain matrix in the linear recursive update gives the smallest expected squared estimation error.

**Setting.** A hidden state $\vec x_k \in \mathbb{R}^d$ stays constant, $\vec x_k = \vec x_{k-1}$, and is observed through counts $\vec y_k \sim \mathrm{Poisson}(B\vec x_k)$ with a known matrix $B$. Here $\vec x_k$ (written $x_k$ in the source) is the true hidden state at time step $k$. The Poisson notation means that, given $\vec x_k$, the components $(\vec y_k)_i$ are independent Poisson random variables with rates $(B\vec x_k)_i$. $\mathbb{E}$ denotes expectation, $\|\cdot\|$ the Euclidean norm, $^\top$ the transpose, and $\mathrm{diag}(\vec v)$ the diagonal matrix with the entries of $\vec v$ on its diagonal.

A linear filter is an estimator of the form $\hat x_k = A_1\hat x_{k-1} + A_2\vec y_k$ with matrices $A_1$, $A_2$. The recursive least-squares estimator is the linear filter

$$\hat x_k = \hat x_{k-1} + K_k\big(\vec y_k - B\hat x_{k-1}\big)$$

with gain matrix $K_k$. Its estimation error covariance is $P_k = \mathbb{E}\big[(\vec x_k - \hat x_k)(\vec x_k - \hat x_k)^\top\big]$, so $P_{k-1}$ is this covariance at the previous step. The covariance of the observations is $V_k = \mathrm{diag}(B\vec x_k)$.

**Theorem.** The same optimality holds for the corresponding recursive least-squares estimator with gain $K_k = P_{k-1}B^\top(BP_{k-1}B^\top + V_k)^{-1}$: among all linear filters, this gain with $V_k = \mathrm{diag}(B\vec x_k)$ minimizes the expected sum of squared errors $J_k = \mathbb{E}\|\hat x_k - \vec x_k\|^2$, i.e. $\partial J_k/\partial K_k = 0$ at this gain.

## Sources

- Donald Ebeigbe, Tyrus Berry, Steven J. Schiff and Timothy Sauer, "Poisson Kalman filter for disease surveillance", *Physical Review Research* 2 (2020), 043028, <https://doi.org/10.1103/physrevresearch.2.043028>. Preprint version: arXiv:2003.11194 (2020), Theorem A.2 (Appendix A), <https://doi.org/10.48550/arXiv.2003.11194>.
