# Optimal gain of the Poisson Kalman filter

This page concerns linear filters that track a hidden epidemic state from Poisson case counts. It asks which gain matrix in a Kalman-type forecast and assimilation filter gives the smallest expected squared estimation error.

**Model.** A hidden epidemic state $\vec x_k \in \mathbb{R}^d$ (for example compartment sizes) and observed counts $\vec y_k$ (patients presenting each day) follow

$$\vec x_k = F\vec x_{k-1} + \vec b_k + \vec\omega_{k-1}, \qquad \vec y_k \sim \mathrm{Poisson}(B\vec x_k)\ \text{(componentwise, conditionally on } \vec x_k),$$

with known matrices $F$, $B$, known forcing $\vec b_k$, and dynamical noise $\vec\omega_k$ of mean zero and covariance $W$, independent of everything else. Here $\vec x_k$ (written $x_k$ in the source) is the true hidden state at time step $k = 0, 1, 2, \dots$. The notation $\vec y_k \sim \mathrm{Poisson}(B\vec x_k)$ means that, given $\vec x_k$, the components $(\vec y_k)_i$ are independent Poisson random variables with rates $(B\vec x_k)_i$. $\mathbb{E}$ denotes expectation, $\|\cdot\|$ the Euclidean norm, $^\top$ the transpose, $I$ the identity matrix, and $\mathrm{diag}(\vec v)$ the diagonal matrix with the entries of $\vec v$ on its diagonal.

A linear filter is an estimator of the form $\hat x_k = A_1\hat x_{k-1} + A_2\vec y_k$ with matrices $A_1$, $A_2$.

**Poisson Kalman filter.** Forecast $\hat x_k^- = F\hat x_{k-1}^+$ (plus the known forcing), $P_k^- = FP_{k-1}^+F^\top + W$; assimilate

$$\hat x_k^+ = \hat x_k^- + K_k\big(\vec y_k - B\hat x_k^-\big), \qquad K_k = P_k^-B^\top\big(BP_k^-B^\top + V_k\big)^{-1}, \qquad V_k = \mathrm{diag}(B\vec x_k),$$

$$P_k^+ = (I - K_kB)P_k^-(I - K_kB)^\top + K_kV_kK_k^\top.$$

Here $\hat x_k^-$ is the forecast of $\vec x_k$, and $\hat x_k^+$ is the estimate of $\vec x_k$ after assimilating $\vec y_k$. The matrices $P_k^-$ and $P_k^+$ are the covariance matrices tracked for these two estimates. $K_k$ is the gain matrix, and $V_k$ is the variance of the Poisson observations. This filter is linear, with $A_1 = (I - K_kB)F$ and $A_2 = K_k$.

**Theorem.** Among all linear filters, the gain $K_k$ above with $V_k = \mathrm{diag}(B\vec x_k)$ minimizes the expected sum of squared errors $J_k = \mathbb{E}\|\hat x_k^+ - \vec x_k\|^2$, i.e. $\partial J_k/\partial K_k = 0$ at this gain.

## Proof sketch

The Poisson observation noise is uncorrelated with the signal, although its variance depends on the signal. This removes the cross term between the state error and the observation noise in the error covariance. As a result, $J_k = \mathrm{tr}\,P_k^+$ has the same quadratic dependence on $K_k$ as in the Gaussian Kalman filter, with the observation covariance replaced by the state-dependent Poisson variance $\mathrm{diag}(B\vec x_k)$. Setting the derivative to zero gives the Kalman-type gain. In practice the unknown $\vec x_k$ in $V_k$ is replaced by the current estimate.

## Sources

- Donald Ebeigbe, Tyrus Berry, Steven J. Schiff and Timothy Sauer, "Poisson Kalman filter for disease surveillance", *Physical Review Research* 2 (2020), 043028, <https://doi.org/10.1103/physrevresearch.2.043028>. Preprint version: arXiv:2003.11194 (2020), Theorem 2.3 (Section 2), <https://doi.org/10.48550/arXiv.2003.11194>.
