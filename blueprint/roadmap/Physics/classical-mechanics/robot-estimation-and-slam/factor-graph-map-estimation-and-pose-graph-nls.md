# Factor-graph MAP estimation and on-manifold pose-graph nonlinear least squares

Maximum a posteriori (MAP) estimation on a Gaussian factor graph over rigid poses $X_1, \dots, X_n \in \mathrm{SE}(d)$ ($d \in \{2, 3\}$) is equivalent to sparse nonlinear least squares on the product manifold $\mathrm{SE}(d)^n$, solved iteratively by on-manifold Gauss–Newton retraction steps $X_i \leftarrow X_i \exp(\delta\xi_i^\wedge)$.

Let $\mathcal{G} = (\mathcal{V}, \mathcal{E})$ be a directed graph with $n = |\mathcal{V}|$ pose vertices $X_i \in \mathrm{SE}(d)$ ($d \in \{2, 3\}$, dimension $p = d(d+1)/2$) and edges $(i, j) \in \mathcal{E}$ carrying noisy relative pose measurements $\tilde Z_{ij} \in \mathrm{SE}(d)$ with symmetric positive-definite information matrices $\Omega_{ij} \in \mathbb{R}^{p \times p}$.

1. **Gaussian factor-graph MAP objective.** Assuming mutually independent zero-mean Gaussian Lie-algebra measurement errors $e_{ij} = \log(\tilde Z_{ij}^{-1} X_i^{-1} X_j)^\vee \in \mathbb{R}^p$ with precision $\Omega_{ij} \succ 0$, maximizing the joint Gaussian posterior density over relative measurements is equivalent to the **pose-graph nonlinear least-squares (NLS)** problem

    $$
    \min_{X = (X_1, \dots, X_n) \in \mathrm{SE}(d)^n} \; F(X) = \frac{1}{2} \sum_{(i, j) \in \mathcal{E}} e_{ij}(X_i, X_j)^\top \Omega_{ij} e_{ij}(X_i, X_j).
    $$

2. **On-manifold Gauss–Newton iteration.** Perturbing each pose locally via the body-frame (left-trivialized right-perturbation) exponential retraction $X_i(\delta\xi_i) = X_i \exp(\delta\xi_i^\wedge)$ ($\delta\xi_i \in \mathbb{R}^p$) and linearizing $e_{ij}$ to first order as $e_{ij} + J_{ij}\delta\xi$ (where $J_{ij} \in \mathbb{R}^{p \times np}$ places $J_{ij,i}$ in block column $i$, $J_{ij,j}$ in block column $j$, and zeros elsewhere) produces the sparse symmetric positive-semidefinite Gauss–Newton normal equations

    $$
    H \, \delta\xi = -b, \qquad H = \sum_{(i,j)\in\mathcal{E}} J_{ij}^\top \Omega_{ij} J_{ij}, \quad b = \sum_{(i,j)\in\mathcal{E}} J_{ij}^\top \Omega_{ij} e_{ij},
    $$

    followed by the manifold retraction update $X_i \leftarrow X_i \exp(\delta\xi_i^\wedge)$ (or damped Levenberg–Marquardt $(H + \lambda I)\delta\xi = -b$, $\lambda > 0$).

## Depends on

- [Homogeneous transformation matrices represent rigid motions](../robot-kinematics/homogeneous-transformation-matrices-represent-rigid-motions.md)
- [The exponential of a screw motion and the product-of-exponentials formula](../robot-kinematics/the-exponential-of-a-screw-motion-and-the-product-of-exponentials-formula.md)

## Proof depends on

- [Homogeneous transformation matrices represent rigid motions](../robot-kinematics/homogeneous-transformation-matrices-represent-rigid-motions.md)

## Sources

- F. Dellaert and M. Kaess, *Factor Graphs for Robot Perception*, Foundations and Trends in Robotics 6(1–2) (2017), 1–139, [doi:10.1561/2300000043](https://doi.org/10.1561/2300000043), factor graphs, MAP inference, and on-manifold nonlinear least squares.
- G. Grisetti, R. Kümmerle, C. Stachniss, and W. Burgard, *A Tutorial on Graph-Based SLAM*, IEEE Intelligent Transportation Systems Magazine 2(4) (2010), 31–43, [doi:10.1109/mits.2010.939925](https://doi.org/10.1109/mits.2010.939925), graph-based SLAM formulation and manifold Gauss–Newton updates.
- T. D. Barfoot, *State Estimation for Robotics*, Cambridge University Press, 2017, [doi:10.1017/9781316671528](https://doi.org/10.1017/9781316671528), Chapter 8, Section 8.3, Pose-graph relaxation, pp. 329–334.
