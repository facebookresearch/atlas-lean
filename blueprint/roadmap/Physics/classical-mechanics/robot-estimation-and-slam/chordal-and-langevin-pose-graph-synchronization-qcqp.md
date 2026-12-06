# Pose-graph synchronization QCQP under Langevin and Gaussian noise

Under isotropic Langevin rotational noise ($\kappa_{ij} > 0$) and isotropic Gaussian translational noise ($\tau_{ij} > 0$), maximum-likelihood pose-graph synchronization over $\mathrm{SE}(d)^n$ ($d \in \{2, 3\}$) is equivalent to a quadratic minimization problem with orthogonality constraints $R_i \in \mathrm{SO}(d)$ and unconstrained translations $t_i \in \mathbb{R}^d$.

Let $\mathcal{G} = (\mathcal{V}, \mathcal{E})$ be a connected directed graph on $n$ vertices ($|\mathcal{V}| = n$) with unknown poses $(R_i, t_i) \in \mathrm{SO}(d) \times \mathbb{R}^d$ ($d \in \{2, 3\}$). Each edge $e = (i, j) \in \mathcal{E}$ carries a noisy relative pose measurement $(\tilde R_{ij}, \tilde t_{ij}) \in \mathrm{SO}(d) \times \mathbb{R}^d$ generated independently by isotropic Langevin rotational noise with concentration $\kappa_{ij} > 0$ (density proportional to $\exp(\kappa_{ij}\langle R_i \tilde R_{ij}, R_j \rangle_F)$) and isotropic Gaussian translational noise with precision $\tau_{ij} > 0$ and mean $R_i^\top(t_j - t_i)$.

Using the Frobenius identity

$$
\|R_j - R_i \tilde R_{ij}\|_F^2 = 2d - 2\operatorname{tr}(\tilde R_{ij}^\top R_i^\top R_j)
$$

and rotational invariance of the Euclidean norm, maximizing the joint log-likelihood is equivalent to the **SE-Sync maximum-likelihood QCQP**:

$$
p_{\mathrm{MLE}}^\star = \min_{\substack{R_i \in \mathrm{SO}(d) \\ t_i \in \mathbb{R}^d}} \; \sum_{(i, j) \in \mathcal{E}} \Big(\kappa_{ij} \big\|R_j - R_i \tilde R_{ij}\big\|_F^2 + \tau_{ij} \big\|t_j - t_i - R_i \tilde t_{ij}\big\|_2^2\Big).
$$

Stacking $R = [R_1 \, \cdots \, R_n] \in \mathbb{R}^{d \times dn}$ and $t = [t_1 \, \cdots \, t_n] \in \mathbb{R}^{d \times n}$ into $X = [R \; t]$, the objective is a homogeneous PSD quadratic form $\operatorname{tr}(M X^\top X)$ subject to $R_i^\top R_i = I_d$ and $\det R_i = +1$.

## Depends on

- [Factor-graph MAP estimation and on-manifold pose-graph nonlinear least squares](factor-graph-map-estimation-and-pose-graph-nls.md)
- [Homogeneous transformation matrices represent rigid motions](../robot-kinematics/homogeneous-transformation-matrices-represent-rigid-motions.md)

## Proof depends on

- [Homogeneous transformation matrices represent rigid motions](../robot-kinematics/homogeneous-transformation-matrices-represent-rigid-motions.md)

## Sources

- D. M. Rosen, L. Carlone, A. S. Bandeira, and J. J. Leonard, *SE-Sync: A Certifiably Correct Algorithm for Synchronization over the Special Euclidean Group*, International Journal of Robotics Research 38(2–3) (2019), 95–125, [doi:10.1177/0278364918784361](https://doi.org/10.1177/0278364918784361), maximum-likelihood $\mathrm{SE}(d)$ synchronization QCQP.
