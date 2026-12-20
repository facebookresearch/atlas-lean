# Implicit nuclear-norm bias in commuting symmetric matrix factorization

For commuting symmetric matrix-sensing measurements, if gradient flow on the factorized parameterization $X = U U^\top$ has a limit as the initialization scale tends to zero and that limit interpolates, it is a minimum nuclear-norm positive semidefinite interpolator.

Let $d \ge 1$ and $m \ge 1$, let $A_1, \dots, A_m \in \mathbb{R}^{d \times d}$ be pairwise commuting symmetric measurement matrices ($A_i A_j = A_j A_i$ for all $i, j$), and let $y \in \mathbb{R}^m$ be realizable by at least one symmetric positive semidefinite matrix $X \succeq 0$ satisfying $\langle A_i, X \rangle = y_i$ for $i = 1, \dots, m$.

Parameterize $X(U) = U U^\top$ with $U \in \mathbb{R}^{d \times d}$ and minimize the unregularized squared loss

$$
F(U) = \frac{1}{4} \sum_{i=1}^{m} \bigl(\langle A_i, U U^\top \rangle - y_i\bigr)^2
$$

by gradient flow $\dot{U}(t) = -\nabla F(U(t))$ initialized at $U_\alpha(0) = \alpha I_d$ with $\alpha > 0$.

Assume that for each sufficiently small $\alpha > 0$ the limit $\hat{X}_\alpha = \lim_{t \to \infty} U_\alpha(t) U_\alpha(t)^\top$ exists, that $\hat{X} = \lim_{\alpha \downarrow 0} \hat{X}_\alpha$ exists, and that $\hat{X}$ interpolates the measurements ($\langle A_i, \hat{X} \rangle = y_i$ for all $i$). Then $\hat{X}$ is a global minimizer of the nuclear norm (equivalently trace) over positive semidefinite interpolators:

$$
\hat{X} \in \arg\min\bigl\{ \operatorname{tr}(X) : X \succeq 0,\; \langle A_i, X \rangle = y_i \text{ for } i = 1, \dots, m \bigr\}.
$$

## Depends on

- [Square loss of a parametrized map](../../two-layer-neural-networks-and-barron-space/empirical-neural-tangent-kernel/sq-loss.md)

## Proof depends on

- [Square loss of a parametrized map](../../two-layer-neural-networks-and-barron-space/empirical-neural-tangent-kernel/sq-loss.md)
- [Global existence and uniqueness for globally Lipschitz ODEs](../../../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/maximal-solutions-and-global-existence/ode-global-exists-of-global-lipschitz.md)

## Expansion

A complete expansion formalizes the commuting eigenbasis reduction:

1. **Simultaneous diagonalization.** Because $A_1, \dots, A_m$ are commuting real symmetric matrices, choose an orthonormal eigenbasis diagonalizing all $A_i$ simultaneously, reducing $U_\alpha(t)$ to diagonal matrices with entries $u_k(t) > 0$ and eigenvalues $x_k(t) = u_k(t)^2$.
2. **Closed-form exponential representation.** Write the signed residual $r_i(t) = y_i - \langle A_i, X(t) \rangle$ and integrate $\dot{x}_k(t) = 2 x_k(t) \sum_{i=1}^m r_i(t) (A_i)_{kk}$ to obtain $x_k(t) = \alpha^2 \exp\bigl(\langle s(t), a^{(k)} \rangle\bigr)$, where $s(t) = 2 \int_0^t r(\tau)\, d\tau$.
3. **KKT optimality in the $\alpha \downarrow 0$ limit.** Using the existence and interpolation of the double limit, verify primal feasibility, dual feasibility and complementary slackness for $\hat{X}$, certifying minimum trace.

## Sources

- S. Gunasekar, B. Woodworth, S. Bhojanapalli, B. Neyshabur, and N. Srebro, *Implicit regularization in matrix factorization*, Advances in Neural Information Processing Systems 30 (NeurIPS 2017), Theorem 1. <https://proceedings.neurips.cc/paper/2017/hash/58191d2a914c6dae66371c9dcdc91b41-Abstract.html>
