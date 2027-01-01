# Regularization and noise in a pessimistic Bellman backup

Use the linear ridge updates of pessimistic value iteration with parameters $\lambda,\beta>0$. For a stage $h\in\{1,\ldots,H\}$ put $V=\widehat V_{h+1}$. Assume the fitted next value $V$ is measurable. Let $w_h(V)$ be $\theta_h+\int_S V\,d\mu_h$ and set

$$
Z_h(V)=\sum_{\tau=1}^K u_h^\tau\bigl(r_h^\tau+V(x_{h+1}^\tau)-(\mathbb B_hV)(x_h^\tau,a_h^\tau)\bigr).
$$

For every state $x$ and action $a$, write $u=\phi(x,a)$ and $L=\|u\|_{\Lambda_h^{-1}}$. The true backup minus the fitted one splits as

$$
(\mathbb B_hV)(x,a)-u^\top\widehat w_h
=\lambda u^\top\Lambda_h^{-1}w_h(V)-u^\top\Lambda_h^{-1}Z_h(V).
$$

The two terms obey

$$
|\lambda u^\top\Lambda_h^{-1}w_h(V)|\le H\sqrt{d\lambda}\,L,
\qquad |u^\top\Lambda_h^{-1}Z_h(V)|\le \|Z_h(V)\|_{\Lambda_h^{-1}} L.
$$

## Depends on

- [Linear MDP with an integral bound on the transition measures](linear-mdp-for-offline-learning.md)
- [Ridge updates for pessimistic value iteration in linear MDPs](linear-pevi-algorithm.md)

## Proof depends on

- [Linear representation and weight bound for a Bellman backup](linear-bellman-backup-weight.md)
- [Cauchy–Schwarz inequality for a positive semidefinite form](../../../../LinearAlgebra/positive-definite-matrices/determinant-inequalities/hadamard-s-inequality-and-determinant-bounds-for/dot-product-mul-vec-sq-le.md)
- [The ridge matrix is positive definite](../../supervised-learning/least-squares-ridge-and-lasso-regression/pos-def-ridge.md)

## Sources

- Y. Jin, Z. Yang and Z. Wang, [*Is Pessimism Provably Efficient for Offline RL?*](https://proceedings.mlr.press/v139/jin21e/jin21e.pdf), ICML 2021, PMLR 139, Algorithm 2; [supplement](https://proceedings.mlr.press/v139/jin21e/jin21e-supp.pdf), §E.2, (E.5) to (E.8).
