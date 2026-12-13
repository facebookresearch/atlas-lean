# Subspace invariance, unbiased covariance update, and large-ensemble limit of the linear EnKF

In a linear-Gaussian state-space model, each perturbed-observation EnKF analysis remains inside the affine span of the forecast ensemble, achieves unbiased expected analysis covariance matching the Kalman update, and converges to the exact Kalman filter as ensemble size tends to infinity.

Consider the [perturbed-observation EnKF cycle](ensemble-kalman-filter-climate-assimilation.md) for a linear-Gaussian system ($x_{k+1} = M_k x_k + \xi_k$, $y_k = H_k x_k + \eta_k$, with $Q_k \succeq 0$, $R_k \succ 0$, and $J \ge 2$ ensemble members).

**Affine subspace confinement.** Because $C_k^{xy} = P_k^f H_k^{\top}$ maps into the column space of forecast anomalies, every analysis member $x_k^{a,(j)}$ lies in the affine span of $\{x_k^{f,(1)}, \dots, x_k^{f,(J)}\}$ (the sequential analogue of the [EKI invariant subspace property](../../../Probability/bayesian-statistics/ensemble-kalman-inversion/eki-mem-span.md)).

**Unbiased expected analysis covariance.** Conditioned on the forecast ensemble with sample covariance $P_k^f$ and gain $K_k = P_k^f H_k^{\top}(H_k P_k^f H_k^{\top} + R_k)^{-1}$, if the synthetic perturbations $\eta_k^{(j)}$ are i.i.d. with mean $0$ and covariance $R_k$, independent of the forecast ensemble, then the sample covariance $P_k^a$ of $\{x_k^{a,(j)}\}_{j=1}^J$ has conditional expectation

$$
\mathbb{E}\!\left[P_k^a \,\middle|\, \{x_k^{f,(j)}\}\right] = (I - K_k H_k)\,P_k^f\,(I - K_k H_k)^{\top} + K_k R_k K_k^{\top} = (I - K_k H_k)\,P_k^f,
$$

matching the exact [Schur form of the Kalman updated covariance](../../../ComputerScience/machine-learning/probabilistic-graphical-models/kalman-filter/update-cov-eq.md) (omitting observation perturbations drops the $+K_k R_k K_k^{\top}$ term and systematically underestimates posterior variance).

**Large-ensemble convergence.** Initializing the step-0 forecast ensemble i.i.d. from the Gaussian prior $x_0^{f,(j)} \sim \mathcal{N}(m_0, C_0)$ and assimilating observations $y_0, \dots, y_k$, for every finite step $k \ge 0$ as $J \to \infty$ the empirical EnKF mean $\bar{x}_k^a$ and covariance $P_k^a$ converge in probability (and in $L^p$ for every $p \ge 1$) to the exact [Kalman filter full-history posterior](../../../ComputerScience/machine-learning/probabilistic-graphical-models/kalman-filter/kalman-filter-is-the-full-history-posterior.md) mean and covariance given $(y_0, \dots, y_k)$.

## Depends on

- [Perturbed-observation ensemble Kalman filter (EnKF) cycle](ensemble-kalman-filter-climate-assimilation.md)
- [Invariant subspace property of ensemble Kalman inversion](../../../Probability/bayesian-statistics/ensemble-kalman-inversion/eki-mem-span.md)
- [Schur form of the updated covariance](../../../ComputerScience/machine-learning/probabilistic-graphical-models/kalman-filter/update-cov-eq.md)
- [The Kalman filter gives the conditional law given the whole observation history](../../../ComputerScience/machine-learning/probabilistic-graphical-models/kalman-filter/kalman-filter-is-the-full-history-posterior.md)

## Proof depends on

- [Perturbed-observation ensemble Kalman filter (EnKF) cycle](ensemble-kalman-filter-climate-assimilation.md)
- [Invariant subspace property of ensemble Kalman inversion](../../../Probability/bayesian-statistics/ensemble-kalman-inversion/eki-mem-span.md)
- [Schur form of the updated covariance](../../../ComputerScience/machine-learning/probabilistic-graphical-models/kalman-filter/update-cov-eq.md)

## Sources

- J. Mandel, L. Cobb, and J. D. Beezley, *On the convergence of the ensemble Kalman filter*, Appl. Math. 56(6) (2011), 533–541, [DOI:10.1007/s10492-011-0031-2](https://doi.org/10.1007/s10492-011-0031-2).
- F. Le Gland, V. Monbet, and V.-D. Tran, *Large sample asymptotics for the ensemble Kalman filter*, in *The Oxford Handbook of Nonlinear Filtering*, Oxford University Press (2011), 598–631, [OUP](https://global.oup.com/academic/product/the-oxford-handbook-of-nonlinear-filtering-9780199532902).
- K. Law, A. Stuart, and K. Zygalakis, *Data Assimilation: A Mathematical Introduction*, Springer (2015), Section 4.2.3, [DOI:10.1007/978-3-319-20325-6](https://doi.org/10.1007/978-3-319-20325-6).
