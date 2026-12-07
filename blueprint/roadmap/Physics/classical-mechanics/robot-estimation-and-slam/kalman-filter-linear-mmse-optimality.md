# Kalman filter linear MMSE optimality without Gaussianity

Even when process and measurement noises are non-Gaussian, the Kalman filter recursion produces the unique minimum mean-square error (LMMSE) estimator of $x_k$ among all affine functions of the observation history $z_{0:k}$, minimizing the error covariance matrix in the Loewner positive-semidefinite order.

Consider the discrete-time linear stochastic system $x_{k+1} = F_k x_k + G_k w_k$, $z_k = H_k x_k + v_k$ ($k \ge 0$), where $x_0, w_0, w_1, \dots, v_0, v_1, \dots$ are finite-variance random vectors that are mutually uncorrelated with $\mathbb{E}[x_0] = \bar x_0$, $\operatorname{Cov}(x_0) = P_0 \succeq 0$, $\mathbb{E}[w_k] = 0$, $\operatorname{Cov}(w_k) = Q_k \succeq 0$, $\mathbb{E}[v_k] = 0$, and $\operatorname{Cov}(v_k) = R_k \succ 0$ (with no Gaussian distribution assumption). Initialize $\hat x_0^- = \bar x_0$ and $P_0^- = P_0$, and define the Kalman filter recursion for $k \ge 0$ by: innovation $\tilde z_k = z_k - H_k \hat x_k^-$, innovation covariance $S_k = H_k P_k^- H_k^\top + R_k \succ 0$, gain $K_k = P_k^- H_k^\top S_k^{-1}$, update $\hat x_k^+ = \hat x_k^- + K_k \tilde z_k$, $P_k^+ = (I - K_k H_k) P_k^-$, and prediction $\hat x_{k+1}^- = F_k \hat x_k^+$, $P_{k+1}^- = F_k P_k^+ F_k^\top + G_k Q_k G_k^\top$.

**Theorem (Kalman linear MMSE optimality).**

1. **Orthogonal innovations.** The innovations $\tilde z_0, \dots, \tilde z_k$ are zero-mean, mutually uncorrelated ($\mathbb{E}[\tilde z_i \tilde z_j^\top] = 0$ for $i \ne j$), span the same affine subspace as $z_0, \dots, z_k$, and satisfy the orthogonality principle $\mathbb{E}[(x_k - \hat x_k^+) z_j^\top] = 0$ for every $0 \le j \le k$.

2. **Loewner-order optimality.** For every affine estimator $\check x_k = a + \sum_{j=0}^k L_j z_j$ of $x_k$ from $z_{0:k}$, the error covariance satisfies

    $$
    \mathbb{E}\big[(x_k - \check x_k)(x_k - \check x_k)^\top\big] \succeq P_k^+ = \mathbb{E}\big[(x_k - \hat x_k^+)(x_k - \hat x_k^+)^\top\big],
    $$

    with equality in trace $\mathbb{E}[\|x_k - \check x_k\|_2^2] = \operatorname{tr}(P_k^+)$ if and only if $\check x_k = \hat x_k^+$ almost surely.

**Proof.** By induction on $k$ starting from $\hat x_0^- = \bar x_0$ and $P_0^- = P_0$, $\hat x_k^-$ is the $L^2$-orthogonal projection of $x_k$ onto the affine span $\mathcal{Z}_{k-1}$ of $z_{0:k-1}$ with error covariance $P_k^-$, so $\tilde z_k = H_k(x_k - \hat x_k^-) + v_k$ is uncorrelated with $\mathcal{Z}_{k-1}$ and has covariance $S_k = H_k P_k^- H_k^\top + R_k \succ 0$. Hence $\mathcal{Z}_k$ splits orthogonally in $L^2$ into $\mathcal{Z}_{k-1}$ and the span of $\tilde z_k$. Projecting $x_k$ onto $\mathcal{Z}_k$ adds the innovation projection

$$
\mathbb{E}[x_k \tilde z_k^\top] S_k^{-1} \tilde z_k = P_k^- H_k^\top S_k^{-1} \tilde z_k = K_k \tilde z_k,
$$

recovering $\hat x_k^+ = \hat x_k^- + K_k \tilde z_k$ and $P_k^+ = (I - K_k H_k)P_k^-$, after which linearity of $x_{k+1} = F_k x_k + G_k w_k$ with $w_k \perp \mathcal{Z}_k$ advances the induction to $\hat x_{k+1}^- = F_k \hat x_k^+$ and $P_{k+1}^-$. For any affine $\check x_k \in \mathcal{Z}_k$, orthogonality of $x_k - \hat x_k^+$ to $\hat x_k^+ - \check x_k \in \mathcal{Z}_k$ yields

$$
\mathbb{E}\big[(x_k - \check x_k)(x_k - \check x_k)^\top\big] = P_k^+ + \mathbb{E}\big[(\hat x_k^+ - \check x_k)(\hat x_k^+ - \check x_k)^\top\big] \succeq P_k^+.
$$

## Expansion

Statement prerequisites:

- [Kalman gain](../../../ComputerScience/machine-learning/probabilistic-graphical-models/kalman-filter/gain.md)
- [Schur form of the updated covariance](../../../ComputerScience/machine-learning/probabilistic-graphical-models/kalman-filter/update-cov-eq.md)

Proof prerequisites:

- [Kalman gain](../../../ComputerScience/machine-learning/probabilistic-graphical-models/kalman-filter/gain.md)
- [Schur form of the updated covariance](../../../ComputerScience/machine-learning/probabilistic-graphical-models/kalman-filter/update-cov-eq.md)

## Background

- [The Kalman filter gives the conditional law given the whole observation history](../../../ComputerScience/machine-learning/probabilistic-graphical-models/kalman-filter/kalman-filter-is-the-full-history-posterior.md): exact Gaussian posterior special case.
- [Recursive and batch Kalman updates agree](../../../ComputerScience/machine-learning/hidden-markov-and-kalman-laws/sequential-kalman-conditioning-over-observation/recursive-eq-batch.md): batch-vs-recursive Gaussian conditioning equivalence.

## Sources

- R. E. Kalman, *A New Approach to Linear Filtering and Prediction Problems*, Journal of Basic Engineering 82(1) (1960), 35–45, [doi:10.1115/1.3662552](https://doi.org/10.1115/1.3662552), orthogonal-projection derivation of linear MMSE filtering.
- T. D. Barfoot, *State Estimation for Robotics*, Cambridge University Press, 2017, [doi:10.1017/9781316671528](https://doi.org/10.1017/9781316671528), Chapter 3, Section 3.3, Recursive discrete-time filtering, pp. 58–70.
