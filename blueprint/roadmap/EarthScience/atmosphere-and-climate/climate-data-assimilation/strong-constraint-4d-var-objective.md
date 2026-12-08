# Strong-constraint four-dimensional variational (4D-Var) objective

Strong-constraint 4D-Var generalizes static 3D-Var across a discrete time assimilation window by minimizing the weighted quadratic misfit to a background initial state and time-distributed observations subject to an exact deterministic forecast model.

Let $n, K \in \mathbb{N}$ and $m_0, \dots, m_K \in \mathbb{N}$ be state and observation dimensions. Let $B \in \mathbb{R}^{n \times n}$ and $R_k \in \mathbb{R}^{m_k \times m_k}$ ($k = 0, \dots, K$) be symmetric positive definite background and observation error covariance matrices, let $x_b \in \mathbb{R}^n$ be the background initial state, let $y_k \in \mathbb{R}^{m_k}$ be observations at window steps $k = 0, \dots, K$, let $\mathcal{M}_k : \mathbb{R}^n \to \mathbb{R}^n$ ($k = 0, \dots, K - 1$) be deterministic forecast maps, and let $H_k : \mathbb{R}^n \to \mathbb{R}^{m_k}$ be observation operators.

For any initial state $x_0 \in \mathbb{R}^n$, generate the deterministic model trajectory $x_{k+1} = \mathcal{M}_k(x_k)$ ($k = 0, \dots, K - 1$). The **strong-constraint 4D-Var cost functional** $J : \mathbb{R}^n \to [0, \infty)$ is

$$
J(x_0) = \frac{1}{2}(x_0 - x_b)^{\top} B^{-1}(x_0 - x_b) + \frac{1}{2}\sum_{k=0}^{K} \bigl(y_k - H_k(x_k)\bigr)^{\top} R_k^{-1}\bigl(y_k - H_k(x_k)\bigr).
$$

When $K = 0$ and $H_0$ is linear, $J$ reduces identically to the [3D-Var cost function](../../../LinearAlgebra/matrix-decompositions/variational-data-assimilation-3d-var/cost.md) of [three-dimensional variational analysis](../../../Probability/statistical-estimation/data-assimilation/three-dimensional-variational-analysis.md). Adding model-error penalty terms with symmetric positive definite covariances $Q_k \succ 0$,

$$
J_{\mathrm{weak}}(x_0, \dots, x_K) = \frac{1}{2}(x_0 - x_b)^{\top} B^{-1}(x_0 - x_b) + \frac{1}{2}\sum_{k=0}^{K} \bigl(y_k - H_k(x_k)\bigr)^{\top} R_k^{-1}\bigl(y_k - H_k(x_k)\bigr) + \frac{1}{2}\sum_{k=0}^{K-1} \bigl(x_{k+1} - \mathcal{M}_k(x_k)\bigr)^{\top} Q_k^{-1}\bigl(x_{k+1} - \mathcal{M}_k(x_k)\bigr),
$$

defines **weak-constraint 4D-Var** over the full trajectory $(x_0, \dots, x_K)$.

## Depends on

- [3D-Var cost function](../../../LinearAlgebra/matrix-decompositions/variational-data-assimilation-3d-var/cost.md)
- [Three-dimensional variational analysis](../../../Probability/statistical-estimation/data-assimilation/three-dimensional-variational-analysis.md)

## Proof depends on

None.

## Sources

- O. Talagrand and P. Courtier, *Variational assimilation of meteorological observations with the adjoint vorticity equation. I: Theory*, Q. J. R. Meteorol. Soc. 113(478) (1987), 1311–1328, Section 2, [DOI:10.1002/qj.49711347812](https://doi.org/10.1002/qj.49711347812).
- K. Law, A. Stuart, and K. Zygalakis, *Data Assimilation: A Mathematical Introduction*, Springer (2015), Sections 2.3.4 and 3.3, [DOI:10.1007/978-3-319-20325-6](https://doi.org/10.1007/978-3-319-20325-6).
- M. Asch, M. Bocquet, and M. Nodet, *Data Assimilation: Methods, Algorithms, and Applications*, SIAM (2016), Chapter 2, [DOI:10.1137/1.9781611974546](https://doi.org/10.1137/1.9781611974546).
