# Averaging kernel matrix and degrees of freedom for signal (DOFS)

In linear optimal estimation the averaging kernel $A = GK$, which equals $I - \hat S S_a^{-1}$, is similar to a symmetric matrix with eigenvalues $\lambda_i^2/(1 + \lambda_i^2) \in (0, 1)$ for the nonzero singular values $\lambda_i$ of the pre-whitened Jacobian, plus zero eigenvalues for unobserved directions, if any; so $0 \le \operatorname{tr} A < \min(n, m)$.

**Setting.** Let $x \in \mathbb{R}^n$ be the atmospheric state, $y = Kx + \varepsilon \in \mathbb{R}^m$ the measurement with $n, m \ge 1$, and $K \in \mathbb{R}^{m \times n}$ the Jacobian of a linear forward model. For a thermal sounding linearized about a reference profile with fixed absorption, row $i$ of $K$ is a quadrature of $\partial B_{\nu_i}/\partial T$ times the [nadir weighting function](nadir-satellite-radiance-weighting-function.md) $W_{\nu_i}$ against the state's vertical basis functions, plus a surface column when surface temperature is part of $x$. Assume $x \sim \mathcal{N}(x_a, S_a)$ independent of $\varepsilon \sim \mathcal{N}(0, S_e)$, with $S_a$ and $S_e$ symmetric positive definite.

**Standing facts from linked results.** By [Bayes' theorem for a linear-Gaussian observation](../../../../Probability/distributions/continuous/gaussian-conditioning/cond-distrib-linear-add-of-indep-fun.md), the retrieval (posterior mean) is $\hat x = x_a + G(y - K x_a)$ with gain $G = S_a K^\top (K S_a K^\top + S_e)^{-1}$, and the posterior covariance is $S_a - S_a K^\top (K S_a K^\top + S_e)^{-1} K S_a$, which by the [Woodbury identity](../../../../LinearAlgebra/matrix-decompositions/variational-data-assimilation-3d-var/woodbury.md) equals $\hat S = (K^\top S_e^{-1} K + S_a^{-1})^{-1}$. With $(K_J, H, P^-, R) = (G, K, S_a, S_e)$, the [Joseph-form covariance update](../../../../Physics/classical-mechanics/robot-estimation-and-slam/joseph-form-covariance-update-and-psd-preservation.md) gives the error split $x - \hat x = (I_n - GK)(x - x_a) - G\varepsilon$ into smoothing error and retrieval noise, and, since $G$ is its optimal gain, the posterior covariance $(I_n - GK) S_a$. Equating the two expressions for the posterior covariance gives the standing corollary $(I_n - GK) S_a = \hat S$, that is, the averaging kernel $A = GK$ satisfies $A = I_n - \hat S S_a^{-1}$.

Let $S_a^{1/2}$ and $S_e^{1/2}$ be the symmetric positive definite square roots, and define the pre-whitened Jacobian

$$
\tilde K = S_e^{-1/2} K S_a^{1/2} \in \mathbb{R}^{m \times n},
$$

with rank $r \le \min(n, m)$ and, when $r \ge 1$, nonzero singular values $\lambda_1 \ge \dots \ge \lambda_r > 0$.

**Theorem.** Let $A = GK$, the averaging kernel.

**1. Spectral form.** $A = S_a^{1/2}\,\tilde K^\top \tilde K\,(\tilde K^\top \tilde K + I_n)^{-1}\,S_a^{-1/2}$. Hence $A$ is similar to a symmetric positive semidefinite matrix, is diagonalizable with real eigenvalues, and its eigenvalues are $\lambda_i^2/(1 + \lambda_i^2) \in (0, 1)$ for $i \le r$, together with $0$ of multiplicity $n - r$ (no zero eigenvalue when $r = n$).

**2. Degrees of freedom for signal.** The trace $d_s = \operatorname{tr} A$ satisfies

$$
d_s = \sum_{i=1}^{r} \frac{\lambda_i^2}{1 + \lambda_i^2} .
$$

If $r = 0$ (that is, $K = 0$), then every eigenvalue of $A$ is $0$ and $d_s = 0 < \min(n, m)$. If $r \ge 1$, then $0 < d_s < r \le \min(n, m)$.

**Proof.** (1) With $K = S_e^{1/2} \tilde K S_a^{-1/2}$ and $K S_a K^\top + S_e = S_e^{1/2}(\tilde K \tilde K^\top + I_m) S_e^{1/2}$, the gain formula gives $GK = S_a^{1/2} \tilde K^\top (\tilde K \tilde K^\top + I_m)^{-1} \tilde K S_a^{-1/2}$, and $\tilde K^\top (\tilde K \tilde K^\top + I_m)^{-1} = (\tilde K^\top \tilde K + I_n)^{-1} \tilde K^\top$. The middle factor is symmetric and is diagonalized by the right singular vectors of $\tilde K$. (2) The trace is invariant under similarity; when $r \ge 1$ each of the $r$ nonzero eigenvalues lies strictly between $0$ and $1$.

**Interpretation.** $d_s$ is an effective dimension, not a literal count: for $n = m = 1$ and $K = S_a = S_e = 1$ the only eigenvalue is $1/2$. Directions with $\lambda_i \gg 1$ contribute almost one degree of freedom and directions with $\lambda_i \ll 1$ about $\lambda_i^2$. The strict bound reflects positive definite $S_e$: finite-noise measurements never fully determine any direction of state space. When the state coordinates index vertical levels, row $j$ of $A$ describes the vertical sensitivity of the retrieved value at level $j$.

## Depends on

- [Nadir satellite thermal radiance weighting function and convex normalization](nadir-satellite-radiance-weighting-function.md)
- [Bayes' theorem for a linear-Gaussian observation](../../../../Probability/distributions/continuous/gaussian-conditioning/cond-distrib-linear-add-of-indep-fun.md)
- [Woodbury identity for positive definite matrices](../../../../LinearAlgebra/matrix-decompositions/variational-data-assimilation-3d-var/woodbury.md)
- [Joseph-form covariance update and positive-semidefinite preservation](../../../../Physics/classical-mechanics/robot-estimation-and-slam/joseph-form-covariance-update-and-psd-preservation.md)

## Proof depends on

- [Bayes' theorem for a linear-Gaussian observation](../../../../Probability/distributions/continuous/gaussian-conditioning/cond-distrib-linear-add-of-indep-fun.md)
- [Woodbury identity for positive definite matrices](../../../../LinearAlgebra/matrix-decompositions/variational-data-assimilation-3d-var/woodbury.md)
- [Joseph-form covariance update and positive-semidefinite preservation](../../../../Physics/classical-mechanics/robot-estimation-and-slam/joseph-form-covariance-update-and-psd-preservation.md)

## Sources

- C. D. Rodgers, Inverse Methods for Atmospheric Sounding: Theory and Practice, World Scientific (2000), Section 2.4, [DOI:10.1142/3171](https://doi.org/10.1142/3171)
