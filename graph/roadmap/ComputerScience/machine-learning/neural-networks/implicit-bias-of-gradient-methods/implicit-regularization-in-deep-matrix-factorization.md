# Singular-value dynamics and implicit low-rank bias of deep matrix factorization

Under gradient flow on a deep linear factorization of an analytic loss from balanced initialization, each singular value of the product evolves with a speed factor that is a power of its own magnitude, absent at depth one.

**Theorem (singular-value dynamics of deep matrix factorization).** Let $\ell : \mathbb{R}^{d \times d'} \to \mathbb{R}$ be real analytic, let $N \ge 1$, and consider gradient flow on $\phi(W_1, \dots, W_N) = \ell(W_N W_{N-1} \cdots W_1)$ from a balanced initialization, $W_{j+1}(0)^\top W_{j+1}(0) = W_j(0) W_j(0)^\top$ for $1 \le j < N$. Then the end-to-end matrix $W(t) = W_N(t) \cdots W_1(t)$ is an analytic function of $t$ and admits an analytic singular value decomposition $W(t) = U(t) S(t) V(t)^\top$, with $U(t), V(t)$ having orthonormal columns and $S(t)$ diagonal, whose diagonal entries $\sigma_1(t), \dots, \sigma_{\min\{d, d'\}}(t)$ are signed singular values, with left and right singular vectors $u_r(t), v_r(t)$. Every $\sigma_r$ satisfies

$$
\frac{d}{dt} \sigma_r(t) = - N \bigl( \sigma_r(t)^2 \bigr)^{1 - 1/N} \bigl\langle \nabla \ell(W(t)), u_r(t) v_r(t)^\top \bigr\rangle ,
$$

and for $N \ge 2$ the signs may be chosen so that $\sigma_r(t) \ge 0$ on the whole interval of existence of the flow.

## Expansion

Analyticity of $\ell$ makes $\phi$ analytic, so the gradient-flow factors and their product are analytic in $t$, which gives the analytic singular value decomposition. Balancedness is preserved by gradient flow, which yields a closed differential equation for the end-to-end matrix, $\dot W = -\sum_{j=1}^N (W W^\top)^{(N-j)/N} \nabla \ell(W) (W^\top W)^{(j-1)/N}$. Differentiating $\sigma_r = u_r^\top W v_r$ along the analytic decomposition and using $u_r^\top (W W^\top)^{\alpha} = \sigma_r^{2\alpha} u_r^\top$ gives the formula. The factor $(\sigma_r^2)^{1 - 1/N}$ is the source's explanation of the tendency of deep factorizations toward low rank; it is an interpretation of the formula, not an additional claim. Pages needed: invariance of balancedness under gradient flow, the end-to-end dynamics, analyticity of solutions of analytic gradient flows, the analytic singular value decomposition, and the derivative of a singular value.

## Depends on

- [Implicit nuclear-norm bias in commuting symmetric matrix factorization](../../supervised-learning/implicit-regularization-of-sgd-in-linear-models/max-margin-implicit-bias-and-capstone/implicit-bias-matrix-factorization-nuclear-norm.md)

## Proof depends on

- [Implicit nuclear-norm bias in commuting symmetric matrix factorization](../../supervised-learning/implicit-regularization-of-sgd-in-linear-models/max-margin-implicit-bias-and-capstone/implicit-bias-matrix-factorization-nuclear-norm.md)

## Sources

- S. Arora, N. Cohen, W. Hu and Y. Luo, *Implicit regularization in deep matrix factorization*, Advances in Neural Information Processing Systems 32 (NeurIPS 2019), 2019; numbering of arXiv:1905.13655v3, Lemma 1 and Theorem 3. <https://arxiv.org/abs/1905.13655v3>
