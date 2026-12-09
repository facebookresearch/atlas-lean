# Multi-index representation learning separates gradient-trained networks from fixed kernels

A two-layer ReLU network of width $m$ trained by Damian, Lee, and Soltanolkotabi's Algorithm 1 (one weight-decayed first-layer step, bias resampling, and second-layer GD) achieves excess $L^1$ loss $\tilde{O}(\sqrt{d r^p \kappa^{2p}/n} + \sqrt{r^p \kappa^{2p}/m} + n^{-1/4})$ for $n \ge \tilde{\Omega}(d^2 \kappa^2 r)$, beating fixed kernels.

Let $d \ge r \ge 1$ and $p \ge 2$ be integers, let $x_i \stackrel{\text{i.i.d.}}{\sim} \mathcal{N}(0, I_d)$, and let $y_i = f^*(x_i) + \varepsilon_i$ with symmetric two-point label noise $\varepsilon_i \stackrel{\text{i.i.d.}}{\sim} \mathrm{Unif}\{\,-\varsigma, \varsigma\,\}$ (Section 2.1), where $f^*(x) = g(U^\top x)$ is a degree-$p$ polynomial normalized to $\mathbb{E}[f^*(x)^2] = 1$ on an unknown $r$-dimensional subspace $U \in \mathbb{R}^{d \times r}$ ($U^\top U = I_r$) satisfying Damian–Lee–Soltanolkotabi Assumptions 1–2 with $H = \mathbb{E}[\nabla^2 f^*(x)]$ of rank $r$ and normalized pseudo-inverse parameter $\kappa = \|H^\dagger\|_{\mathrm{op}} / \sqrt{r}$.

Train a two-layer ReLU network of width $m$ via Algorithm 1 (subtract the fitted linear part $\alpha + \beta \cdot x$, take one first-layer gradient step with $\eta_1 = \tilde{O}(\sqrt{d})$ and weight decay $\lambda_1 = \eta_1^{-1}$, re-sample biases, and run $T = \tilde{\Theta}(\eta^{-1} \lambda^{-1})$ steps of gradient descent with learning rate $\eta$ and weight decay $\lambda$ on the second layer $a$ using the same data, where $\lambda$ is a suitable weight decay and $\eta$ is sufficiently small). Then (Theorem 1) whenever $n \ge \tilde{\Omega}(d^2 \kappa^2 r)$ and $d \ge \tilde{\Omega}(\kappa r^{3/2})$, with probability at least $0.99$,

$$
\mathbb{E}_{x, y}\bigl[|f_{\theta(T)}(x) - y|\bigr] - \varsigma \le \tilde{O}\left(\sqrt{\frac{d \, r^p \kappa^{2 p}}{n}} + \sqrt{\frac{r^p \kappa^{2 p}}{m}} + \frac{1}{n^{1/4}}\right).
$$

For fixed $\kappa$, this gives sample complexity $n = \tilde{O}(d^2 r + d r^p)$ (further reduced to $d^2 r + r^p$ in Theorem 3 when fresh data is drawn after the first step), which contrasts with the lower bound for random features and NTK methods requiring $d^p$ samples to learn any degree-$p$ polynomial (Damian–Lee–Soltanolkotabi, Section 1).

## Depends on

- [Multi-index target models and Fourier–Hermite expansions](multi-index-model-and-boolean-fourier-expansion.md)
- [Fixed-kernel lower bound for high-dimensional spherical targets](fixed-kernel-lower-bound-for-single-index-models.md)

## Proof depends on

- [Gaussian Hermite inner-product identity](hermite-gaussian-inner-product-identity.md)
- [Fixed-kernel lower bound for high-dimensional spherical targets](fixed-kernel-lower-bound-for-single-index-models.md)

## Expansion

A complete expansion structures the proof of Theorem 1 and Theorem 3 of Damian, Lee, and Soltanolkotabi (2022):

1. **Subspace recovery via Stein's second-order identity.** Subtract the linear term $\alpha + \beta \cdot x$ and use $\mathbb{E}[y (x x^\top - I_d)] = \mathbb{E}[\nabla^2 f^*(x)]$ with weight decay $\lambda_1 = \eta_1^{-1}$ to show that after one first-layer gradient step with $n \ge \tilde{\Omega}(d^2 \kappa^2 r)$ and $d \ge \tilde{\Omega}(\kappa r^{3/2})$, the first-layer weight rows align with $\operatorname{span}(U)$.
2. **Low-dimensional ReLU expressivity after bias resampling.** Prove that re-sampling biases over the recovered $r$-dimensional subspace approximates every degree-$p$ polynomial on $\mathbb{R}^r$ with second-layer norm $O(r^{p/2} \kappa^p)$.
3. **Second-layer generalization (Theorems 1 and 3).** Apply Rademacher complexity bounds on the same sample (yielding $d^2 r + d r^p$ in Theorem 1) or on an independent second split (yielding $d^2 r + r^p$ in Theorem 3).

## Sources

- A. Damian, J. Lee, and M. Soltanolkotabi, *Neural networks can learn representations with gradient descent*, Proceedings of the 35th Conference on Learning Theory (COLT 2022), PMLR 178, 5413–5452, Algorithm 1, Theorem 1, and Theorem 3. <https://proceedings.mlr.press/v178/damian22a.html>
