# Dimension-free effective regularization in ridge and kernel ridge regression

Under Cheng and Montanari's Assumption 1, the finite-sample bias $B_X(\lambda)$ and variance $V_X(\lambda)$ of dimension-free ridge regression concentrate with probability $1 - O_k(n^{-D+1})$ around deterministic equivalents $B_n(\lambda)$ and $V_n(\lambda)$ governed by the self-consistent effective regularization $\lambda_*(\lambda)$.

Let $n \ge 1$, let $x_1, \dots, x_n$ be i.i.d. centered feature vectors satisfying Cheng–Montanari Assumption 1: trace-class covariance $\Sigma = \sum_{i \ge 1} \sigma_i v_i v_i^\top$ normalized to $\|\Sigma\|_{\mathrm{op}} = \sigma_1 = 1$, target $\beta$ obeying $\|\beta\|_{\Sigma^{-1}} = \|\Sigma^{-1/2} \beta\|_2 < \infty$, spectral tail condition $\sum_{l \ge k} \sigma_l \le d_\Sigma(n) \sigma_k$ for all $1 \le k \le \min(n, d)$ with $d_\Sigma(n) \ge n$, and $x_i = \Sigma^{1/2} z_i$ where $z_i$ has either independent $C_x$-sub-Gaussian coordinates or convex Lipschitz concentration. Observe $y_i = \langle x_i, \beta \rangle + \varepsilon_i$ with noise variance $\tau^2$.

Define the **effective regularization** $\lambda_*(\lambda) > 0$ as the unique positive root of

$$
\lambda_*(\lambda) = \lambda + \frac{\lambda_*(\lambda)}{n} \operatorname{Tr}\Bigl(\Sigma \bigl(\Sigma + \lambda_*(\lambda) I\bigr)^{-1}\Bigr),
$$

and set $\gamma_n = \frac{1}{n} \operatorname{Tr}(\Sigma^2 (\Sigma + \lambda_* I)^{-2})$, $V_n(\lambda) = \frac{\tau^2 \gamma_n}{1 - \gamma_n}$, and $B_n(\lambda) = \frac{\lambda_*^2}{1 - \gamma_n} \langle \beta, \Sigma (\Sigma + \lambda_* I)^{-2} \beta \rangle$. Writing $\beta = \Sigma^{1/2} \theta$, define (Equations (24)–(27))

$$
\chi_n(\lambda) = 1 + \frac{\sigma_{\lfloor \eta n \rfloor} d_\Sigma \log^2(d_\Sigma)}{n \lambda}, \qquad \kappa = \min\left\{\frac{\lambda}{\lambda_*},\; 1 - \frac{\lambda}{\lambda_*}\right\} > 0, \qquad \rho(\lambda) = \frac{R_0(\lambda_*, 1; \theta \theta^\top / \|\theta\|_2^2)}{R_0(\lambda_*, 1; I)},
$$

where $R_0(\zeta, \mu; Q) = \operatorname{Tr}(\Sigma^{1/2} Q \Sigma^{1/2} (\zeta I + \mu \Sigma)^{-1})$. For any positive integers $k, D$, under Cheng–Montanari Theorem 1 (Equations (28)–(29)), assuming $\chi_n(\lambda)^3 \log^2 n \le C n \kappa^{4.5}$, $n^{-2D+1} = O\bigl(\sqrt{\kappa^3 \log^2 n / (n \max\{1, \lambda\})}\bigr)$, and $n = \Omega_{k, D}(1)$ (plus $\chi_n(\lambda)^3 \log^2 n \le C n \kappa^{4.5} \sqrt{\rho(\lambda)}$ and $\lambda k n^{-1/k} \le \kappa / 2$ for bias), with probability $1 - O_k(n^{-D+1})$,

$$
|V_X(\lambda) - V_n(\lambda)| = O_{k, C_x, D}\left(\frac{\chi_n(\lambda)^3 \log^2 n}{n^{1 - 1/k} \kappa^{9.5}}\right) V_n(\lambda), \qquad |B_X(\lambda) - B_n(\lambda)| = O_{k, C_x, D}\left(\frac{\lambda_*^{k+1}}{n \kappa^3} + \frac{\chi_n(\lambda)^3 \log^2 n}{\sqrt{\rho(\lambda)} n^{1 - 1/k} \kappa^{8.5}}\right) B_n(\lambda).
$$

For overparameterized ridgeless regression ($\lambda = 0$, $n < d$, $\sigma_n > 0$), Theorem 3 proves the analogous variance and bias approximations on the event $\{s_{\min} \ge 8 \lambda_*(0) \kappa\}$, where $s_{\min}$ is the smallest nonzero eigenvalue of $\frac{1}{n} X^\top X$.

## Depends on

- [Effective rank $r_k$](../eff-rank.md)
- [Ridge estimate](../../least-squares-ridge-and-lasso-regression/ridge-estimate.md)

## Proof depends on

- [Effective rank $r_k$](../eff-rank.md)
- [Ridge estimate](../../least-squares-ridge-and-lasso-regression/ridge-estimate.md)

## Sources

- C. Cheng and A. Montanari, *Dimension free ridge regression*, The Annals of Statistics 52(6) (2024), 2879–2912, Assumption 1, Theorem 1 (Equations (28)–(29)), Remark 3.1, and Theorem 3. <https://doi.org/10.1214/24-AOS2449>
