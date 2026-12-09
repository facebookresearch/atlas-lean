# Perturbed-observation ensemble Kalman filter (EnKF) cycle

The perturbed-observation Ensemble Kalman Filter propagates an ensemble of $J \ge 2$ climate model states through nonlinear dynamics and assimilates observations derivative-free using a Kalman gain built from empirical forecast covariances and synthetically perturbed observations.

Let $n, m \in \mathbb{N}$ and $J \ge 2$, let $\mathcal{M}_k : \mathbb{R}^n \to \mathbb{R}^n$ be forecast maps with model-error noise $\xi_k^{(j)} \sim \mathcal{N}(0, Q_k)$, let $H_k : \mathbb{R}^n \to \mathbb{R}^m$ be observation operators, and let $R_k \in \mathbb{R}^{m \times m}$ be symmetric positive definite observation-error covariances.

Starting from an initial forecast ensemble $\{x_0^{f,(j)}\}_{j=1}^J$, each cycle of the **perturbed-observation Ensemble Kalman Filter (EnKF)** updates the ensemble at step $k \ge 0$ and forecasts to step $k + 1$ in two stages.

**Analysis at step $k$.** Compute the [ensemble mean](../../../Probability/bayesian-statistics/ensemble-kalman-inversion/ensemble-mean.md) $\bar{x}_k^f$ and observation mean $\bar{y}_k^f = \frac{1}{J}\sum_{j=1}^J H_k(x_k^{f,(j)})$, and form the empirical state–observation cross-covariance and observation covariance

$$
C_k^{xy} = \frac{1}{J - 1}\sum_{j=1}^J \bigl(x_k^{f,(j)} - \bar{x}_k^f\bigr)\bigl(H_k(x_k^{f,(j)}) - \bar{y}_k^f\bigr)^{\top}, \qquad C_k^{yy} = \frac{1}{J - 1}\sum_{j=1}^J \bigl(H_k(x_k^{f,(j)}) - \bar{y}_k^f\bigr)\bigl(H_k(x_k^{f,(j)}) - \bar{y}_k^f\bigr)^{\top}.
$$

With empirical Kalman gain $K_k = C_k^{xy}(C_k^{yy} + R_k)^{-1}$ (well-defined because $C_k^{yy} \succeq 0$ and $R_k \succ 0$) and i.i.d. perturbations $\eta_k^{(j)} \sim \mathcal{N}(0, R_k)$, update each member by the [ensemble Kalman step](../../../Probability/bayesian-statistics/ensemble-kalman-inversion/eki-step.md) with covariance $\frac{J-1}{J}R_k$ and datum $y_k+\eta_k^{(j)}$ for member $j$. The covariance factor compensates for the linked step’s $1/J$ normalization, giving

$$
x_k^{a,(j)} = x_k^{f,(j)} + K_k\bigl(y_k + \eta_k^{(j)} - H_k(x_k^{f,(j)})\bigr),
$$

generalizing the exact linear-Gaussian [Kalman filter update](../../../ComputerScience/machine-learning/probabilistic-graphical-models/kalman-filter/update.md) without requiring tangent-linear or adjoint models.

**Forecast to step $k + 1$.** Propagate each analysis member forward through the forecast model: $x_{k+1}^{f,(j)} = \mathcal{M}_k(x_k^{a,(j)}) + \xi_k^{(j)}$.

## Expansion

Statement prerequisites:

- [Ensemble mean](../../../Probability/bayesian-statistics/ensemble-kalman-inversion/ensemble-mean.md)
- [One step of ensemble Kalman inversion](../../../Probability/bayesian-statistics/ensemble-kalman-inversion/eki-step.md)
- [Kalman filter update](../../../ComputerScience/machine-learning/probabilistic-graphical-models/kalman-filter/update.md)

## Sources

- G. Evensen, *Data Assimilation: The Ensemble Kalman Filter*, 2nd ed., Springer (2009), Chapter 4, [DOI:10.1007/978-3-642-03711-5](https://doi.org/10.1007/978-3-642-03711-5).
- K. Law, A. Stuart, and K. Zygalakis, *Data Assimilation: A Mathematical Introduction*, Springer (2015), Section 4.2.3, [DOI:10.1007/978-3-319-20325-6](https://doi.org/10.1007/978-3-319-20325-6).
