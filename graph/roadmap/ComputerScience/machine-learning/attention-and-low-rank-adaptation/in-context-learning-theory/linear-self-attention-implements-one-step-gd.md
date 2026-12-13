# Single-layer linear self-attention implements one step of gradient descent

A single residual linear self-attention layer with explicit block-diagonal key-query and value weights maps the prompt matrix $E$ to the exact prediction of one gradient-descent step from $w_0 = 0$ on the in-context squared loss.

Let $d \ge 1$, $n \ge 1$, and $\eta > 0$, and let $E \in \mathbb{R}^{(d+1) \times (n+1)}$ be an in-context linear regression prompt matrix with columns $(x_1, y_1)^\top, \dots, (x_n, y_n)^\top, (x_{\mathrm{query}}, 0)^\top$.

Consider the masked single-head residual linear self-attention update

$$
\tilde{E} = E + W_P W_V E \cdot \frac{1}{n} M E^\top W_K^\top W_Q E, \qquad M = \begin{pmatrix} I_n & 0 \\ 0 & 0 \end{pmatrix} \in \mathbb{R}^{(n+1) \times (n+1)},
$$

which masks out the query column from acting as a key/value. Choose the block matrices

$$
W_K^\top W_Q = \begin{pmatrix} I_d & 0 \\ 0 & 0 \end{pmatrix}, \qquad W_P W_V = \begin{pmatrix} 0 & 0 \\ 0 & \eta \end{pmatrix} \in \mathbb{R}^{(d+1) \times (d+1)}.
$$

Then the bottom-right entry of $\tilde{E}$ equals

$$
\tilde{E}_{d+1, n+1} = \left\langle \frac{\eta}{n} \sum_{i=1}^{n} y_i x_i,\; x_{\mathrm{query}} \right\rangle = \langle w_1, x_{\mathrm{query}} \rangle,
$$

where $w_1 = w_0 - \eta \nabla \hat{L}_n(w_0)$ is the exact result of one gradient descent step of step size $\eta$ from $w_0 = 0$ on the empirical in-context squared-error objective $\hat{L}_n(w) = \frac{1}{2n}\sum_{i=1}^n (w^\top x_i - y_i)^2$, so that $w_1 = \frac{\eta}{n}\sum_{i=1}^n y_i x_i$. With the sign convention $W_P W_V = \operatorname{diag}(0, -\eta)$ instead, one layer turns every training label entry into the residual $y_j - \langle w_1, x_j \rangle$. For every $T \ge 0$, applying $T$ identical layers with this sign to $E$ leaves the covariate rows unchanged, turns every training label entry into $y_j - \langle w_T, x_j \rangle$, and gives the query-label entry $-\langle w_T, x_{\mathrm{query}} \rangle$, where $w_0 = 0$ and $w_{t+1} = w_t - \eta \nabla \hat{L}_n(w_t)$ are the gradient-descent iterates. If $I_d$ is replaced in $W_K^\top W_Q$ by any symmetric matrix $\Gamma \in \mathbb{R}^{d \times d}$, the same holds for the training label entries and the query-label entry with the preconditioned iterates $w^\Gamma_0 = 0$ and $w^\Gamma_{t+1} = w^\Gamma_t - \eta \Gamma \nabla \hat{L}_n(w^\Gamma_t)$ (Ahn et al., Section 4, Lemma 1).

## Sources

- J. von Oswald, E. Niklasson, E. Randazzo, J. Sacramento, A. Mordvintsev, A. Zhmoginov, and M. Vladymyrov, *Transformers learn in-context by gradient descent*, Proceedings of the 40th International Conference on Machine Learning (ICML 2023), PMLR 202, 35151–35174, Proposition 1. <https://proceedings.mlr.press/v202/von-oswald23a.html>
- K. Ahn, X. Cheng, H. Daneshmand, and S. Sra, *Transformers learn to implement preconditioned gradient descent for in-context learning*, Advances in Neural Information Processing Systems 36 (NeurIPS 2023), Section 2 and Section 4 (Lemma 1). <https://proceedings.neurips.cc/paper_files/paper/2023/hash/8ed3d610ea4b68e7afb30ea7d01422c6-Abstract-Conference.html>
