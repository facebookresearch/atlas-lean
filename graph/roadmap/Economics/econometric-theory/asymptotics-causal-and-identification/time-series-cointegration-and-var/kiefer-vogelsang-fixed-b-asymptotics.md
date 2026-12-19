# Kiefer-Vogelsang fixed-b asymptotics for HAR tests

When the kernel bandwidth is a fixed fraction of the sample size, the long-run variance estimator is inconsistent but t and Wald statistics converge to pivotal functionals of Brownian bridges that depend only on the kernel and the bandwidth fraction.

**Setting.** Consider a linear regression $y_t=x_t^\top\beta+u_t$ with OLS residuals $\hat u_t$, $\hat v_t=x_t\hat u_t$ and partial sums $\hat S_t=\sum_{j\le t}\hat v_j$. Assume $T^{-1}\sum_{t\le\lfloor rT\rfloor}x_tx_t^\top\to rQ$ uniformly in $r$ with $Q$ positive definite, and $T^{-1/2}\sum_{t\le\lfloor rT\rfloor}x_tu_t\Rightarrow\Lambda W_k(r)$ with $\Lambda\Lambda^\top=\Omega$ positive definite. Let

$$
\hat\Omega_b=T^{-1}\sum_{t,s}k\Big(\frac{t-s}{bT}\Big)\hat v_t\hat v_s^\top,\qquad b\in(0,1]\ \text{fixed},
$$

with $k$ a kernel such as Bartlett or quadratic spectral.

**Theorem (Kiefer and Vogelsang 2005).** $\hat\Omega_b\Rightarrow\Lambda P(b,\tilde W_k)\Lambda^\top$, where $\tilde W_k(r)=W_k(r)-rW_k(1)$ and $P(b,\cdot)$ is a kernel-specific random matrix (for Bartlett, $P(b,\tilde W)=\tfrac{2}{b}\int_0^1\tilde W\tilde W^\top dr-\tfrac{1}{b}\int_0^{1-b}(\tilde W(r+b)\tilde W(r)^\top+\tilde W(r)\tilde W(r+b)^\top)dr$). Consequently the Wald statistic for $q$ linear restrictions with $\hat\Omega_b$ converges to

$$
W_q(1)^\top P(b,\tilde W_q)^{-1}W_q(1),
$$

a pivotal law depending only on $q$, $k$ and $b$, with the analogous limit for t statistics; it approximates finite-sample size more accurately than the chi-square approximation.

## Depends on

None.

## Proof depends on

None.

## Expansion

- Express $\hat\Omega_b$ as a double sum in $\hat S_t$ via summation by parts.
- Apply the functional central limit theorem to $T^{-1/2}\hat S_{\lfloor rT\rfloor}\Rightarrow\Lambda\tilde W_k(r)$ and the continuous mapping theorem.
- Show the limit of the Wald statistic is free of $\Lambda$ by invariance.

## Sources

- N. M. Kiefer and T. J. Vogelsang (2005), [A New Asymptotic Theory for Heteroskedasticity-Autocorrelation Robust Tests](https://doi.org/10.1017/s0266466605050565), Econometric Theory 21(6).
