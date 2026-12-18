# Adjoint gradient formula for strong-constraint 4D-Var

For differentiable forecast and observation operators, one forward integration of the model followed by one backward integration of the transpose tangent-linear adjoint recursion computes the exact gradient of the strong-constraint 4D-Var cost with respect to the initial state, at a cost independent of the number of control variables.

Let $J : \mathbb{R}^n \to [0, \infty)$ be the [strong-constraint 4D-Var objective](strong-constraint-4d-var-objective.md) with symmetric positive definite $B \in \mathbb{R}^{n \times n}$ and $R_k \in \mathbb{R}^{m_k \times m_k}$ ($k = 0, \dots, K$). Suppose $\mathcal{M}_k \in C^1(\mathbb{R}^n; \mathbb{R}^n)$ ($k = 0, \dots, K - 1$) and $H_k \in C^1(\mathbb{R}^n; \mathbb{R}^{m_k})$ ($k = 0, \dots, K$).

Fix $x_0 \in \mathbb{R}^n$, compute the forward trajectory $x_{k+1} = \mathcal{M}_k(x_k)$, and write $\mathbf{M}_k = D\mathcal{M}_k(x_k) \in \mathbb{R}^{n \times n}$ and $\mathbf{H}_k = DH_k(x_k) \in \mathbb{R}^{m_k \times n}$ for the tangent-linear Jacobians along the trajectory. Define the backward adjoint variables $\lambda_K, \lambda_{K-1}, \dots, \lambda_0 \in \mathbb{R}^n$ recursively by

$$
\lambda_K = \mathbf{H}_K^{\top} R_K^{-1}\bigl(y_K - H_K(x_K)\bigr), \qquad \lambda_k = \mathbf{M}_k^{\top} \lambda_{k+1} + \mathbf{H}_k^{\top} R_k^{-1}\bigl(y_k - H_k(x_k)\bigr) \quad (k = K - 1, \dots, 0).
$$

Then by [finite-horizon adjoint backpropagation](../../../ComputerScience/machine-learning/neural-networks/finite-horizon-adjoint-via-augmented-state-backp/aug-gradient-eq-backward.md) (taking the background penalty as the initial cost and the weighted observation misfits as stage costs), $J$ is continuously differentiable at $x_0$ with exact Euclidean gradient

$$
\nabla J(x_0) = B^{-1}(x_0 - x_b) - \lambda_0.
$$

Setting $\nabla J(x_0) = 0$ generalizes the [3D-Var normal equations](../../../LinearAlgebra/matrix-decompositions/orthogonalization-and-least-squares/variational-data-assimilation-3d-var/normal-equation.md) across the entire time window.

## Depends on

- [Strong-constraint four-dimensional variational (4D-Var) objective](strong-constraint-4d-var-objective.md)
- [Augmented-state gradient equals the backward adjoint recursion](../../../ComputerScience/machine-learning/neural-networks/finite-horizon-adjoint-via-augmented-state-backp/aug-gradient-eq-backward.md)
- [Normal equations for the 3D-Var analysis](../../../LinearAlgebra/matrix-decompositions/orthogonalization-and-least-squares/variational-data-assimilation-3d-var/normal-equation.md)

## Proof depends on

- [Strong-constraint four-dimensional variational (4D-Var) objective](strong-constraint-4d-var-objective.md)
- [Augmented-state gradient equals the backward adjoint recursion](../../../ComputerScience/machine-learning/neural-networks/finite-horizon-adjoint-via-augmented-state-backp/aug-gradient-eq-backward.md)

## Sources

- O. Talagrand and P. Courtier, *Variational assimilation of meteorological observations with the adjoint vorticity equation. I: Theory*, Q. J. R. Meteorol. Soc. 113(478) (1987), 1311–1328, Section 2, [DOI:10.1002/qj.49711347812](https://doi.org/10.1002/qj.49711347812).
- M. Asch, M. Bocquet, and M. Nodet, *Data Assimilation: Methods, Algorithms, and Applications*, SIAM (2016), Chapter 2, [DOI:10.1137/1.9781611974546](https://doi.org/10.1137/1.9781611974546).
