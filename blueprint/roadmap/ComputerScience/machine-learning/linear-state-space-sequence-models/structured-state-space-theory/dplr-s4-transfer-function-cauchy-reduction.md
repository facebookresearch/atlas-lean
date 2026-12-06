# S4 DPLR transfer function reduction to a Cauchy kernel

For a diagonal-plus-low-rank state matrix $A = \Lambda - P Q^*$ under bilinear discretization, Woodbury's identity reduces the discrete SSM transfer function at roots of unity to $(r+1)^2$ Cauchy matrix-vector products (four for rank $1$).

Let $N \ge 1$ and $L \ge 1$ be integers, let $\Delta > 0$, and let $A \in \mathbb{C}^{N \times N}$ be a **diagonal-plus-low-rank (DPLR)** matrix $A = \Lambda - P Q^*$ where $\Lambda = \operatorname{diag}(\lambda_1, \dots, \lambda_N)$ and $P, Q \in \mathbb{C}^{N \times r}$ (rank $r \ge 1$; for HiPPO-LegS, $A$ is unitarily conjugate to a DPLR matrix with $r = 1$).

Let $(\bar{A}, \bar{B}, \bar{C})$ be the bilinear discretization of $(A, B, C)$ at step $\Delta$, with length-$L$ truncated convolution kernel $\bar{K}_k = \bar{C} \bar{A}^k \bar{B}$ ($0 \le k \le L - 1$) and truncated generating function $\hat{K}_L(z) = \sum_{k=0}^{L-1} \bar{K}_k z^k$. Writing $\tilde{C} = \bar{C} (I_N - \bar{A}^L)$, at every $L$-th root of unity $z$ ($z^L = 1$) for which $I_N - z \bar{A}$ is invertible, $\hat{K}_L(z) = \tilde{C} (I_N - z \bar{A})^{-1} \bar{B}$; at the remaining roots, $\hat{K}_L(z)$ is given by its defining finite sum.

For every $L$-th root of unity $z \ne -1$ such that $g(z) = \frac{2}{\Delta} \frac{1 - z}{1 + z}$ avoids $\sigma(\Lambda)$ and $\sigma(A)$, let $R(z) = (g(z) I_N - \Lambda)^{-1}$ be the diagonal resolvent. Then the Woodbury matrix identity gives

$$
\hat{K}_L(z) = \frac{2}{1 + z} \left[ \tilde{C} R(z) B - \tilde{C} R(z) P \Bigl(I_r + Q^* R(z) P\Bigr)^{-1} Q^* R(z) B \right].
$$

Every inner term has the Cauchy form $\sum_{j=1}^N \frac{u_j v_j}{g(z) - \lambda_j}$. Evaluating $\hat{K}_L(z)$ by this formula at every $L$-th root of unity $z = \omega_L^m$ where its conditions hold, and by the finite sum at the remaining roots (including $z = -1$ when $L$ is even), reduces computing $\bar{K}$ to $(r + 1)^2$ Cauchy matrix-vector products (four for rank $r = 1$) and one inverse FFT, in $\tilde{O}(N + L)$ operations for fixed $r$ instead of $O(N^2 L)$.

## Depends on

- [Time-invariant state-space layers are lower-triangular Toeplitz matrices](../lti-ssm-eq-lower-toeplitz.md)
- [Continuous-time LTI state-space models and bilinear discretization](continuous-time-lti-state-space-and-discretization.md)

## Proof depends on

- [Time-invariant state-space layers are lower-triangular Toeplitz matrices](../lti-ssm-eq-lower-toeplitz.md)
- [Continuous-time LTI state-space models and bilinear discretization](continuous-time-lti-state-space-and-discretization.md)
- [HiPPO-LegS scaled Legendre projection and state-space matrix](hippo-legs-measure-and-operator.md)

## Sources

- A. Gu, K. Goel, and C. Ré, *Efficiently modeling long sequences with structured state spaces*, Tenth International Conference on Learning Representations (ICLR 2022), Theorem 3 and Appendix C (Lemmas C.3 and C.4). <https://openreview.net/forum?id=uYLFoz1vlAC>
