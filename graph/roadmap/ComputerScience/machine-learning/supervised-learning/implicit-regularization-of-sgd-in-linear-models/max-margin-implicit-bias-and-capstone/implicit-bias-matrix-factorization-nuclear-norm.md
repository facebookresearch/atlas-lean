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

- Define $\mathcal A(X)=(\langle A_i,X\rangle)_{i=1}^m$, $\mathcal A^*(r)=\sum_{i=1}^mr_iA_i$, $X_t=U_\alpha(t)U_\alpha(t)^\top$ along the gradient flow from $U_\alpha(0)=\alpha I_d$, the residual $r_t=\mathcal A(X_t)-y$, $s_t=-\int_0^tr_\tau\,d\tau$, $\hat X_\alpha=\lim_{t\to\infty}X_t$ when it exists, and $\beta=-\log\alpha$ (Gunasekar et al., 2017, arXiv:1705.09280v1, Sections 1–4). The source assumes linearly independent measurement matrices; the displayed flow identities do not require independence. To apply a result using independence to redundant measurements, one must also justify the reduction for the loss and flow, not just for the feasible set.
- Prove that $\dot X_t=-\mathcal A^*(r_t)X_t-X_t\mathcal A^*(r_t)$ for all $t\ge0$ (Gunasekar et al., 2017, arXiv:1705.09280v1, Section 3, eq. (4)).
- Prove that if $A_1,\dots,A_m$ commute, then $X_t=\exp(\mathcal A^*(s_t))X_0\exp(\mathcal A^*(s_t))$ for all $t\ge0$ (stated without proof in Gunasekar et al., 2017, arXiv:1705.09280v1, Section 4, eq. (7)).
- Prove that a positive semidefinite $X$ with $\mathcal A(X)=y$ minimizes $\|X\|_*$ over positive semidefinite $X'$ with $\mathcal A(X')=y$ if some $\nu\in\mathbb R^m$ satisfies $\mathcal A^*(\nu)\preceq I$ and $(I-\mathcal A^*(\nu))X=0$ (stated without proof in Gunasekar et al., 2017, arXiv:1705.09280v1, Section 4, eq. (6)).
- Prove that pairwise commuting real symmetric matrices $A_1,\dots,A_m$ have a common orthonormal eigenbasis $v_1,\dots,v_d$ (stated without proof in Gunasekar et al., 2017, arXiv:1705.09280v1, Section 4, proof of Theorem 1).
- In the common eigenbasis, $X_0=\alpha^2 I$ and the exponential representation make $X_t$ diagonal at each finite time for every $\alpha>0$. Diagonality passes to $\hat X_\alpha$ whenever it exists, in particular for all sufficiently small scales by hypothesis, and then to $\hat X$ (Gunasekar et al., Section 4, proof of Theorem 1).
- Prove that $v_k^\top\hat X_\alpha v_k\to v_k^\top\hat Xv_k$ as $\alpha\to0$ for each $k$ (Gunasekar et al., 2017, arXiv:1705.09280v1, Section 4, proof of Theorem 1).
- **Conditional calculation.** Show that, with $\lambda_k(\cdot)$ the eigenvalue at $v_k$, if $s_\infty(\beta)=\lim_{t\to\infty}s_t$ exists, then $\lambda_k(\hat X_\alpha)=\exp(2\lambda_k(\mathcal A^*(s_\infty(\beta)))-2\beta)$ (Gunasekar et al., 2017, arXiv:1705.09280v1, Section 4, the conditional exponential calculation in the proof of Theorem 1).
- **Conditional calculation.** Show that if $s_\infty(\beta)$ exists for all large $\beta$, then, with $\nu(\beta)=s_\infty(\beta)/\beta$, $\lambda_k(\mathcal A^*(\nu(\beta)))\to1$ as $\beta\to\infty$ for each $k$ with $\lambda_k(\hat X)>0$ (Gunasekar et al., 2017, arXiv:1705.09280v1, Section 4, the conditional logarithmic calculation in the proof of Theorem 1, eq. (8)).
- **Conditional calculation.** Show that if $s_\infty(\beta)$ exists for all large $\beta$, then, with $\nu(\beta)=s_\infty(\beta)/\beta$, $\lambda_k(\mathcal A^*(\nu(\beta)))<1$ for all sufficiently large $\beta$, for each $k$ with $\lambda_k(\hat X)=0$ (Gunasekar et al., 2017, arXiv:1705.09280v1, Section 4, the conditional logarithmic calculation in the proof of Theorem 1, eqs. (9) and (10)).
- **Pending:** construct a finite $\nu\in\mathbb R^m$ with $\mathcal A^*(\nu)\preceq I$ and $\mathcal A^*(\nu)\hat X=\hat X$ under the hypotheses of this page. The preceding conditional calculations do not by themselves produce such a certificate. For example, with one scalar unit measurement and target zero, $X_t=\alpha^2/(1+2\alpha^2 t)$ converges to zero while $s_t=-\tfrac12\log(1+2\alpha^2 t)$ diverges.

A complete expansion formalizes the commuting eigenbasis reduction:

1. **Simultaneous diagonalization.** Because $A_1, \dots, A_m$ are commuting real symmetric matrices, choose an orthonormal eigenbasis diagonalizing all $A_i$ simultaneously, reducing $U_\alpha(t)$ to diagonal matrices with entries $u_k(t) > 0$ so that $X_t = U_\alpha(t)U_\alpha(t)^\top$ has eigenvalues $x_k(t) = u_k(t)^2$.
2. **Closed-form exponential representation.** In the common basis set $a_i^{(k)}=(A_i)_{kk}$. With the residual $r_t=\mathcal A(X_t)-y$ above, $\dot x_k=-2x_k\langle r_t,a^{(k)}\rangle$ and $x_k(t)=\alpha^2\exp(2\langle s_t,a^{(k)}\rangle)$. Using target minus prediction instead would reverse the sign of the residual.

## Sources

- S. Gunasekar, B. Woodworth, S. Bhojanapalli, B. Neyshabur, and N. Srebro, *Implicit regularization in matrix factorization*, Advances in Neural Information Processing Systems 30 (NeurIPS 2017), Theorem 1. <https://proceedings.neurips.cc/paper/2017/hash/58191d2a914c6dae66371c9dcdc91b41-Abstract.html>
- arXiv:1705.09280v1 (2017), read; published as S. Gunasekar, B. Woodworth, S. Bhojanapalli, B. Neyshabur and N. Srebro, *Advances in Neural Information Processing Systems* 30 (NeurIPS 2017).
