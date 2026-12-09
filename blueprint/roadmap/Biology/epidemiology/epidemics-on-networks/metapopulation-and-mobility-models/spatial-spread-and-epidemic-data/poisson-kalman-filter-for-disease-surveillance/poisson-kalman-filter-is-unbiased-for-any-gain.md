# Poisson Kalman filter is unbiased for any gain

This page concerns the two-step (forecast and assimilation) Kalman-type filter for a hidden epidemic state observed through Poisson case counts. It asks whether the filter's estimation error is zero on average, whatever gain matrices the assimilation step uses.

**Model.** A hidden epidemic state $\vec x_k \in \mathbb{R}^d$ (for example compartment sizes) and observed counts $\vec y_k$ (patients presenting each day) follow

$$\vec x_k = F\vec x_{k-1} + \vec b_k + \vec\omega_{k-1}, \qquad \vec y_k \sim \mathrm{Poisson}(B\vec x_k)\ \text{(componentwise, conditionally on } \vec x_k),$$

with known matrices $F$, $B$, known deterministic forcing $\vec b_k$, and dynamical noise $\vec\omega_k$ of mean zero and covariance $W$, independent of everything else. Here $\vec x_k$ (written $x_k$ in the source) is the true hidden state at time step $k = 0, 1, 2, \dots$; it is in general a random vector, and $\vec x_0$ is the state at the initial step $k = 0$. The notation $\vec y_k \sim \mathrm{Poisson}(B\vec x_k)$ means that, given $\vec x_k$, the components $(\vec y_k)_i$ are independent Poisson random variables with rates $(B\vec x_k)_i$. $\mathbb{E}$ denotes expectation.

**Two-step filter.** The filter starts from an initial estimate $\hat x_0^+$. At each step $k \ge 1$ it first forecasts $\hat x_k^- = F\hat x_{k-1}^+ + \vec b_k$ (the model applied to the current estimate, plus the known forcing). It then assimilates the new observation by

$$\hat x_k^+ = \hat x_k^- + K_k\big(\vec y_k - B\hat x_k^-\big),$$

where $K_k$ is a fixed (non-random) matrix called the gain matrix. Thus $\hat x_k^-$ is the forecast of $\vec x_k$, and $\hat x_k^+$ is the estimate of $\vec x_k$ after assimilating $\vec y_k$. The filter is called unbiased when its estimation error has mean zero, $\mathbb{E}[\hat x_k^+ - \vec x_k] = 0$, that is, $\mathbb{E}\hat x_k^+ = \mathbb{E}\vec x_k$.

**Theorem.** If $\mathbb{E}[\hat x_0^+ - \vec x_0] = 0$, then for every choice of gains $K_k$ the two-step filter is unbiased: $\mathbb{E}[\hat x_k^+ - \vec x_k] = 0$ for all $k$.

## Proof sketch

Because Poisson noise is conditionally mean-zero, $\mathbb{E}[\vec y_k - B\vec x_k] = 0$, so the innovation $\vec y_k - B\hat x_k^-$ has mean $B\,\mathbb{E}[\vec x_k - \hat x_k^-]$. The forecast error $\vec x_k - \hat x_k^- = F(\vec x_{k-1} - \hat x_{k-1}^+) + \vec\omega_{k-1}$ has mean zero whenever the previous estimate is unbiased, since $\vec\omega_{k-1}$ has mean zero. Hence $\mathbb{E}[\hat x_k^+ - \vec x_k] = (I - K_kB)\,\mathbb{E}[\hat x_k^- - \vec x_k] = 0$, and induction on $k$ gives unbiasedness for any gain.

## Sources

- Donald Ebeigbe, Tyrus Berry, Steven J. Schiff and Timothy Sauer, "Poisson Kalman filter for disease surveillance", *Physical Review Research* 2 (2020), 043028, <https://doi.org/10.1103/physrevresearch.2.043028>. Preprint version: arXiv:2003.11194 (2020), Theorem 2.2 (Section 2), <https://doi.org/10.48550/arXiv.2003.11194>.
