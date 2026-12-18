# Equivalence of linear-Gaussian 4D-Var and the Kalman smoother

When both the forecast dynamics and observation operators are linear and all prior and observation errors are independent Gaussians, strong-constraint 4D-Var has a unique global minimizer equal to the Bayesian MAP / Kalman smoother mean, whose terminal state coincides identically with the Kalman filter posterior mean.

Let $B \in \mathbb{R}^{n \times n}$ and $R_k \in \mathbb{R}^{m_k \times m_k}$ ($k = 0, \dots, K$) be symmetric positive definite, let $M_k \in \mathbb{R}^{n \times n}$ and $H_k \in \mathbb{R}^{m_k \times n}$ be linear operators, and consider the linear-Gaussian state-space model with prior $x_0 \sim \mathcal{N}(x_b, B)$, deterministic evolution $x_{k+1} = M_k x_k$, and independent observations $y_k = H_k x_k + \eta_k$ with $\eta_k \sim \mathcal{N}(0, R_k)$. Define the stacked observation operator $\mathcal{H} \in \mathbb{R}^{(\sum m_k) \times n}$ with block rows $H_k M_{k-1} \cdots M_0$ and block-diagonal noise covariance $\mathcal{R} = \operatorname{diag}(R_0, \dots, R_K) \succ 0$.

**Strict convexity and unique minimizer.** The [strong-constraint 4D-Var objective](strong-constraint-4d-var-objective.md) has symmetric positive definite Hessian

$$
\nabla^2 J = B^{-1} + \mathcal{H}^{\top} \mathcal{R}^{-1} \mathcal{H} \succ 0,
$$

and therefore admits a unique global minimizer $x_0^a$ solving the [adjoint stationarity condition](adjoint-gradient-for-4d-var.md) $\nabla J(x_0^a) = 0$, matching the [3D-Var Kalman-form minimizer](../../../Probability/statistical-estimation/data-assimilation/three-dimensional-variational-analysis.md) on the stacked observation vector $y = (y_0, \dots, y_K)$.

**Bayesian MAP and Kalman-smoother equivalence.** The [Bayesian posterior](../../../Probability/bayesian-statistics/bayesian-inverse-problems/posterior.md) $p(x_0 \mid y_0, \dots, y_K)$ is Gaussian with mean $x_0^a$ and covariance $(B^{-1} + \mathcal{H}^{\top}\mathcal{R}^{-1}\mathcal{H})^{-1}$, and the propagated end-of-window analysis $x_K^a = M_{K-1}\cdots M_0 x_0^a$ equals the [Kalman filter full-history posterior mean](../../../ComputerScience/machine-learning/probabilistic-graphical-models/kalman-filter/kalman-filter-is-the-full-history-posterior.md) at step $K$.

Analogously, adding independent Gaussian model noise $\xi_k \sim \mathcal{N}(0, Q_k)$ ($Q_k \succ 0$) makes weak-constraint 4D-Var equivalent to the exact fixed-interval Rauch–Tung–Striebel Kalman smoother over $(x_0, \dots, x_K)$.

## Depends on

- [Strong-constraint four-dimensional variational (4D-Var) objective](strong-constraint-4d-var-objective.md)
- [Weak-constraint four-dimensional variational (4D-Var) cost functional](weak-constraint-four-dvar-cost.md)
- [Adjoint gradient formula for strong-constraint 4D-Var](adjoint-gradient-for-4d-var.md)
- [Three-dimensional variational analysis](../../../Probability/statistical-estimation/data-assimilation/three-dimensional-variational-analysis.md)
- [The Kalman filter gives the conditional law given the whole observation history](../../../ComputerScience/machine-learning/probabilistic-graphical-models/kalman-filter/kalman-filter-is-the-full-history-posterior.md)
- [Posterior measure of a potential](../../../Probability/bayesian-statistics/bayesian-inverse-problems/posterior.md)

## Proof depends on

- [Adjoint gradient formula for strong-constraint 4D-Var](adjoint-gradient-for-4d-var.md)
- [Three-dimensional variational analysis](../../../Probability/statistical-estimation/data-assimilation/three-dimensional-variational-analysis.md)
- [The Kalman filter gives the conditional law given the whole observation history](../../../ComputerScience/machine-learning/probabilistic-graphical-models/kalman-filter/kalman-filter-is-the-full-history-posterior.md)
- [Woodbury identity for positive definite matrices](../../../LinearAlgebra/matrix-decompositions/orthogonalization-and-least-squares/variational-data-assimilation-3d-var/woodbury.md)

## Sources

- M. Fisher, M. Leutbecher, and G. A. Kelly, *On the equivalence between Kalman smoothing and weak-constraint four-dimensional variational data assimilation*, Q. J. R. Meteorol. Soc. 131(613) (2005), 3235–3246, [DOI:10.1256/qj.04.142](https://doi.org/10.1256/qj.04.142).
- K. Law, A. Stuart, and K. Zygalakis, *Data Assimilation: A Mathematical Introduction*, Springer (2015), Sections 3.1 and 3.3, [DOI:10.1007/978-3-319-20325-6](https://doi.org/10.1007/978-3-319-20325-6).
