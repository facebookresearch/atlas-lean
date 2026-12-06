# Infinite-width limit of the neural tangent kernel

For an $L$-hidden-layer feedforward network ($L \ge 1$) in NTK parameterization with i.i.d. standard Gaussian weights, as hidden widths tend to infinity sequentially, the empirical NTK at initialization converges in probability to a deterministic kernel.

Let $L \ge 1$ be the number of hidden layers, let $n_0 = d \ge 1$ and $n_{L+1} = 1$, and let $\sigma : \mathbb{R} \to \mathbb{R}$ be a Lipschitz-continuous non-polynomial activation function with polynomially bounded derivative. Consider an $L$-hidden-layer network in **NTK parameterization**, with hidden widths $n_1, \dots, n_L \ge 1$, bias scale $\beta \ge 0$, and i.i.d. $\mathcal{N}(0, 1)$ parameters $\theta = (W^{(0)}, b^{(0)}, \dots, W^{(L)}, b^{(L)})$:

$$
\alpha^{(0)}(x) = x, \qquad \tilde{\alpha}^{(\ell+1)}(x) = \frac{1}{\sqrt{n_\ell}} W^{(\ell)} \alpha^{(\ell)}(x) + \beta b^{(\ell)}, \qquad \alpha^{(\ell)}(x) = \sigma\bigl(\tilde{\alpha}^{(\ell)}(x)\bigr),
$$

with output $f_\theta(x) = \tilde{\alpha}^{(L+1)}(x)$. Let $\Theta^{(L+1)}_\theta(x, x')$ be the empirical neural tangent kernel $\langle \nabla_\theta f_\theta(x), \nabla_\theta f_\theta(x') \rangle$.

As $n_1 \to \infty, \dots, n_L \to \infty$ sequentially, for every pair of inputs $x, x' \in \mathbb{R}^d$, $\Theta^{(L+1)}_\theta(x, x')$ converges in probability to a deterministic positive-semidefinite limiting kernel $\Theta^{(L+1)}_\infty(x, x')$ defined recursively alongside the NNGP covariance kernels $\Sigma^{(1)}(x, x') = \frac{1}{n_0} x^\top x' + \beta^2$ and $\Theta^{(1)}_\infty = \Sigma^{(1)}$ by

$$
\Theta^{(\ell+1)}_\infty(x, x') = \Theta^{(\ell)}_\infty(x, x') \, \dot{\Sigma}^{(\ell+1)}(x, x') + \Sigma^{(\ell+1)}(x, x'), \qquad \ell = 1, \dots, L,
$$

where for $(u, v) \sim \mathcal{N}(0, \Sigma^{(\ell)}|_{x, x'})$, $\Sigma^{(\ell+1)}(x, x') = \mathbb{E}[\sigma(u)\sigma(v)] + \beta^2$ and $\dot{\Sigma}^{(\ell+1)}(x, x') = \mathbb{E}[\sigma'(u)\sigma'(v)]$.

## Depends on

- [Empirical neural tangent kernel](../ntk.md)

## Proof depends on

- [Empirical neural tangent kernel](../ntk.md)

## Sources

- A. Jacot, F. Gabriel, and C. Hongler, *Neural tangent kernel: convergence and generalization in neural networks*, Advances in Neural Information Processing Systems 31 (NeurIPS 2018), Theorem 1. <https://proceedings.neurips.cc/paper/2018/hash/5a4be1fa34e62bb8a6ec6b91d2462f5a-Abstract.html>
