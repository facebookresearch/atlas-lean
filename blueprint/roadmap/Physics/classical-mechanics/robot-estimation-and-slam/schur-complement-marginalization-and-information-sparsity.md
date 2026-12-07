# Schur complement marginalization and information-matrix sparsity

Eliminating the landmark (or marginalized pose) block $x_L$ from a symmetric positive-definite SLAM information matrix $\Lambda$ produces the positive-definite Schur complement $\Lambda_P^{\mathrm{red}} \succ 0$, which yields the exact Gaussian marginal posterior over poses $x_P$ and creates fill-in edges strictly between pairs of poses co-observing eliminated landmarks.

Consider a linearized Gaussian SLAM / bundle-adjustment information system over robot poses $x_P \in \mathbb{R}^{n_P}$ and landmarks $x_L \in \mathbb{R}^{n_L}$ with symmetric positive-definite joint information matrix and information vector

$$
\Lambda = \begin{bmatrix} \Lambda_{PP} & \Lambda_{PL} \\ \Lambda_{LP} & \Lambda_{LL} \end{bmatrix} \succ 0, \qquad \eta = \begin{bmatrix} \eta_P \\ \eta_L \end{bmatrix}, \qquad \Lambda_{LP} = \Lambda_{PL}^\top,
$$

representing the joint density $p(x) \propto \exp(-\frac{1}{2} x^\top \Lambda x + \eta^\top x)$. Then:

1. **Exact Schur-complement marginalization.** $\Lambda_{LL} \succ 0$ is invertible, the Schur complement

    $$
    \Lambda_P^{\mathrm{red}} = \Lambda_{PP} - \Lambda_{PL} \Lambda_{LL}^{-1} \Lambda_{LP}, \qquad \eta_P^{\mathrm{red}} = \eta_P - \Lambda_{PL} \Lambda_{LL}^{-1} \eta_L
    $$

    is symmetric positive definite, the reduced linear system $\Lambda_P^{\mathrm{red}} x_P^\star = \eta_P^{\mathrm{red}}$ gives the exact pose block of the joint MAP solution $\Lambda x^\star = \eta$, and the exact marginal Gaussian posterior over $x_P$ is

    $$
    p(x_P) \propto \exp\Big(-\frac{1}{2} x_P^\top \Lambda_P^{\mathrm{red}} x_P + (\eta_P^{\mathrm{red}})^\top x_P\Big)
    $$

    with marginal covariance $(\Lambda_P^{\mathrm{red}})^{-1}$.

2. **Landmark block-diagonality and co-visibility fill-in.** When there are no landmark-to-landmark factors, $\Lambda_{LL}$ is block diagonal with blocks $\Lambda_{L_1}, \dots, \Lambda_{L_m}$, so

    $$
    \Lambda_P^{\mathrm{red}} = \Lambda_{PP} - \sum_{\ell=1}^m \Lambda_{P, L_\ell} \Lambda_{L_\ell}^{-1} \Lambda_{L_\ell, P},
    $$

    requiring $O(m)$ independent small-block inversions and adding nonzero off-diagonal fill-in between pose blocks $(i, j)$ only if poses $i$ and $j$ both observe a common landmark $L_\ell$.

**Proof.** Because $\Lambda \succ 0$, its principal submatrix $\Lambda_{LL}$ and Schur complement $\Lambda_P^{\mathrm{red}}$ are both symmetric positive definite. Block Gaussian elimination

$$
\begin{bmatrix} I & -\Lambda_{PL}\Lambda_{LL}^{-1} \\ 0 & I \end{bmatrix} \Lambda \begin{bmatrix} I & 0 \\ -\Lambda_{LL}^{-1}\Lambda_{LP} & I \end{bmatrix} = \operatorname{blkdiag}\big(\Lambda_P^{\mathrm{red}},\, \Lambda_{LL}\big)
$$

completes the square in $x_L$ around $\mu_L(x_P) = \Lambda_{LL}^{-1}(\eta_L - \Lambda_{LP} x_P)$:

$$
-\frac{1}{2} x^\top \Lambda x + \eta^\top x = -\frac{1}{2} x_P^\top \Lambda_P^{\mathrm{red}} x_P + (\eta_P^{\mathrm{red}})^\top x_P - \frac{1}{2}(x_L - \mu_L)^\top \Lambda_{LL} (x_L - \mu_L) + \text{const};
$$

integrating out $x_L \in \mathbb{R}^{n_L}$ multiplies by the constant $(2\pi)^{n_L/2}(\det\Lambda_{LL})^{-1/2}$, proving part 1. Part 2 follows immediately by expanding $\Lambda_{PL}\Lambda_{LL}^{-1}\Lambda_{LP}$ when $\Lambda_{LL}$ is block diagonal.

## Depends on

- [Factor-graph MAP estimation and on-manifold pose-graph nonlinear least squares](factor-graph-map-estimation-and-pose-graph-nls.md)
- [Positive definiteness of Schur complements](../../../LinearAlgebra/positive-definite-matrices/positive-definiteness-of-schur-complements/schur-complement-pos-def.md)

## Proof depends on

- [Factor-graph MAP estimation and on-manifold pose-graph nonlinear least squares](factor-graph-map-estimation-and-pose-graph-nls.md)
- [Positive definiteness of Schur complements](../../../LinearAlgebra/positive-definite-matrices/positive-definiteness-of-schur-complements/schur-complement-pos-def.md)

## Sources

- F. Dellaert and M. Kaess, *Factor Graphs for Robot Perception*, Foundations and Trends in Robotics 6(1–2) (2017), 1–139, [doi:10.1561/2300000043](https://doi.org/10.1561/2300000043), variable elimination, Schur complement, and sparsity fill-in.
- T. D. Barfoot, *State Estimation for Robotics*, Cambridge University Press, 2017, [doi:10.1017/9781316671528](https://doi.org/10.1017/9781316671528), Chapter 8, Section 8.3.4, Exploiting sparsity, p. 333.
