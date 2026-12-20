# Chambolle–Pock primal-dual hybrid gradient algorithm

The Chambolle–Pock primal-dual hybrid gradient (PDHG) algorithm solves convex-concave saddle-point problems $\min_{x \in X} \max_{y \in Y} \langle K x, y \rangle + g(x) - f^*(y)$ by alternating proximal updates on $f^*$ and $g$ with an extrapolated primal step, and is equivalent to a preconditioned proximal point method when $\theta = 1$.

Let $X, Y$ be real Hilbert spaces (typically finite-dimensional), let $K \colon X \to Y$ be a bounded linear operator with operator norm $\|K\|$, and let $g \in \mathcal{F}_{0, \infty}(X)$ and $f \in \mathcal{F}_{0, \infty}(Y)$ (so $f^* \in \mathcal{F}_{0, \infty}(Y)$). Given primal and dual step sizes $\tau, \sigma > 0$, extrapolation weight $\theta \in [0, 1]$, and initial points $(x^0, y^0) \in X \times Y$, the primal-first **Chambolle–Pock (PDHG) algorithm** iterates

$$
x^{k+1} = \operatorname{prox}_{\tau g}\bigl(x^k - \tau K^* y^k\bigr), \qquad \bar{x}^{k+1} = x^{k+1} + \theta(x^{k+1} - x^k), \qquad y^{k+1} = \operatorname{prox}_{\sigma f^*}\bigl(y^k + \sigma K \bar{x}^{k+1}\bigr).
$$

When $\theta = 1$, writing $z^k = (x^k, y^k)$ and defining the maximally monotone saddle-point operator $T(x, y) := (\partial g(x) + K^* y,\, \partial f^*(y) - K x)$ together with the self-adjoint preconditioner

$$
M := \begin{pmatrix} \frac{1}{\tau} I_X & -K^* \\ -K & \frac{1}{\sigma} I_Y \end{pmatrix},
$$

the iteration is algebraically identical to the **preconditioned proximal point method** $0 \in T(z^{k+1}) + M(z^{k+1} - z^k)$. By the Schur complement condition, $M$ is strictly positive definite whenever $\tau \sigma \|K\|^2 < 1$.

## Depends on

- [The proximal map of a lower semicontinuous convex function](../../../projections-regularization-and-variational-inequalities/moreau-decomposition/proximal-map-of-a-convex-function.md)
- [Monotone and maximally monotone operators](../function-and-operator-interpolation/monotone-and-maximally-monotone-operators.md)
- [Positive definiteness of a block matrix via the Schur complement](../../../../../LinearAlgebra/positive-definite-matrices/sylvester-s-criterion/from-blocks.md)

## Proof depends on

- [The proximal map of a lower semicontinuous convex function](../../../projections-regularization-and-variational-inequalities/moreau-decomposition/proximal-map-of-a-convex-function.md)
- [Fenchel conjugate](../../../optimality-conditions-duality-and-subdifferentials/fenchel-moreau-theorem/fenchel-conj.md)
- [Positive definiteness of a block matrix via the Schur complement](../../../../../LinearAlgebra/positive-definite-matrices/sylvester-s-criterion/from-blocks.md)

## Sources

- A. Chambolle and T. Pock, "A first-order primal-dual algorithm for convex problems with applications to imaging," *Journal of Mathematical Imaging and Vision* 40(1):120–145, 2011, Algorithm 1, [doi:10.1007/s10851-010-0251-1](https://doi.org/10.1007/s10851-010-0251-1).
- B. He and X. Yuan, "Convergence analysis of primal-dual algorithms for a saddle-point problem: from contraction perspective," *SIAM Journal on Imaging Sciences* 5(1):119–149, 2012, Section 2, [doi:10.1137/100814494](https://doi.org/10.1137/100814494).
