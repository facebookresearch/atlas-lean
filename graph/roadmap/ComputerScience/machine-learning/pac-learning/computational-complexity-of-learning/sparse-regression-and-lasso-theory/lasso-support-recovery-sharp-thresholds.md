# Sharp thresholds for Lasso support recovery via primal-dual witness

For Gaussian random designs with incoherence, the Lasso recovers the signed support when $n > 2(1+\nu)\theta_u k\log(p-k) + k + 1$ and fails when $n < 2(1-\nu)\theta_\ell k\log(p-k)$, a sharp threshold when $\theta_u = \theta_\ell$.

Let $y = X\beta^\star + w$ with rows of $X \in \mathbb{R}^{n \times p}$ i.i.d. $N(0, \Sigma)$ and $w \sim N(0, \sigma^2I_n)$ independent of $X$, $\beta^\star$ supported on $S$ with $|S| = k$, and $\rho_n = \min_{i \in S}|\beta^\star_i|$. Assume $\lambda_{\min}(\Sigma_{SS}) \ge C_{\min} > 0$, $\lambda_{\max}(\Sigma) \le C_{\max} < \infty$, $\|(\Sigma_{SS})^{-1}\|_\infty \le D_{\max} < \infty$ and incoherence $\|\Sigma_{S^cS}\Sigma_{SS}^{-1}\|_\infty \le 1 - \gamma$ with $\gamma \in (0,1]$. With the conditional covariance $Q = \Sigma_{S^c|S} = \Sigma_{S^cS^c} - \Sigma_{S^cS}\Sigma_{SS}^{-1}\Sigma_{SS^c}$, define $\rho_u(Q) = \max_iQ_{ii}$ and $\rho_\ell(Q) = \frac12\min_{i \ne j}(Q_{ii} + Q_{jj} - 2Q_{ij})$, and set $\theta_u = \rho_u(Q)/(C_{\min}\gamma^2)$ and $\theta_\ell = \rho_\ell(Q)/(C_{\max}(2 - \gamma)^2)$. Consider sequences with $k \to \infty$, $n - k \to \infty$ and $p - k \to \infty$, and the Lasso with penalty $\lambda_n\|\beta\|_1$ on $\frac{1}{2n}\|y - X\beta\|_2^2$.

**Theorem (Wainwright).** Fix $\nu > 0$. (i) If $n > 2(1 + \nu)\theta_uk\log(p - k) + k + 1$, $\lambda_n \to 0$, $n\lambda_n^2/\log(p - k) \to \infty$ and $\rho_n^{-1}\big(\lambda_n + \sqrt{\log k/n}\big) \to 0$, then the Lasso has a unique solution with the signed support of $\beta^\star$ with probability tending to one. (ii) If $n < 2(1 - \nu)\theta_\ell k\log(p - k)$, then for every non-increasing sequence $\lambda_n > 0$ the probability that the Lasso recovers the signed support tends to zero. For $\Sigma = I$ one has $\theta_u = \theta_\ell = 1$ and the threshold is sharp at $n \approx 2k\log(p - k)$.

## Expansion

The primal-dual witness constructs the oracle solution restricted to $S$, sets the dual on $S$ by the signs, and defines the dual off $S$ from the KKT equations; recovery succeeds iff this dual is strictly feasible, $\|z_{S^c}\|_\infty < 1$. Conditioned on $X_S$, the off-support dual entries are Gaussian with variance determined by $\Sigma$, and Gaussian maxima over $p - k$ coordinates exceed one exactly when $n$ is below $2k\log(p-k)$ times the threshold constants. A good expansion adds pages for the primal-dual witness and the conditional Gaussian analysis.

## Depends on

- [Lagrangian Lasso objective](../../../../../Probability/linear-models-multivariate/lasso-error-bounds-under-restricted-eigenvalues/lasso-objective.md)
- [Irrepresentable condition and model selection consistency of the Lasso](lasso-irrepresentable-condition-sign-consistency.md)

## Proof depends on

- [Irrepresentable condition and model selection consistency of the Lasso](lasso-irrepresentable-condition-sign-consistency.md)
- [Basic inequality for the Lagrangian Lasso](../../../../../Probability/linear-models-multivariate/lasso-error-bounds-under-restricted-eigenvalues/lasso-basic-inequality.md)

## Sources

- Martin J. Wainwright, *Sharp thresholds for high-dimensional and noisy sparsity recovery using l1-constrained quadratic programming (Lasso)*, IEEE Transactions on Information Theory 55(5) (2009), Theorems 1-3 (sharp thresholds for Lasso support recovery). <https://doi.org/10.1109/tit.2009.2016018>
