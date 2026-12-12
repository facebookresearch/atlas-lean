# Gradient descent finds global minima of deep neural networks

Du, Lee, Li, Wang and Zhai proved that randomly initialized gradient descent drives the training loss of sufficiently wide deep networks, fully connected or residual, to zero at a linear rate, because the Gram matrix stays close to its initialization.

**Theorem (Du–Lee–Li–Wang–Zhai, 2019).** Let $(x_i, y_i)_{i \le n}$ be training data with $x_i \in \mathbb{R}^d$, $\|x_i\|_2 = 1$ and $|y_i| = O(1)$. Let the activation $\sigma$ satisfy $|\sigma(0)| \le c$, be $c$-Lipschitz with $c$-Lipschitz derivative, and be analytic and not a polynomial (for example the softplus), and let $c_\sigma = (\mathbb{E}_{z \sim N(0,1)}\sigma(z)^2)^{-1}$. Consider two depth-$H$ architectures of width $m$, with $W^{(1)} \in \mathbb{R}^{m \times d}$, $W^{(h)} \in \mathbb{R}^{m \times m}$ for $2 \le h \le H$, output weights $a \in \mathbb{R}^m$ and $f(x) = a^{\mathsf T}x^{(H)}$:

- (a) fully connected: $x^{(0)} = x$ and $x^{(h)} = \sqrt{c_\sigma/m}\,\sigma(W^{(h)}x^{(h-1)})$ for $1 \le h \le H$;
- (b) residual: the first layer lifts the input, $x^{(1)} = \sqrt{c_\sigma/m}\,\sigma(W^{(1)}x)$, and $x^{(h)} = x^{(h-1)} + \frac{c_{\mathrm{res}}}{H\sqrt m}\sigma(W^{(h)}x^{(h-1)})$ for $2 \le h \le H$, with a small constant $0 < c_{\mathrm{res}} < 1$.

All parameters, including the output layer, are initialized randomly as in the source and trained by gradient descent on $L(\theta) = \frac12\sum_i(f(\theta, x_i) - y_i)^2$. Let $\lambda_0 = \lambda_{\min}(K^{(H)})$ be the least eigenvalue of the architecture's limiting Gram matrix $K^{(H)}$, assumed positive (it is positive for nondegenerate data). For every $\delta \in (0, 1)$, with probability at least $1 - \delta$ over the initialization, the loss satisfies $L(\theta(k)) \le (1 - \eta\lambda_0/2)^kL(\theta(0))$ for all $k \ge 1$, provided:

1. (Theorem 5.1, fully connected) $m = \Omega\bigl(2^{O(H)}\max\{\frac{n^4}{\lambda_0^4}, \frac n\delta, \frac{n^2\log(Hn/\delta)}{\lambda_0^2}\}\bigr)$ and $\eta = O\bigl(\frac{\lambda_0}{n^22^{O(H)}}\bigr)$;
2. (Theorem 6.1, residual) $m = \Omega\bigl(\max\{\frac{n^4}{\lambda_0^4H^6}, \frac{n^2}{\lambda_0^2H^2}, \frac n\delta, \frac{n^2\log(Hn/\delta)}{\lambda_0^2}\}\bigr)$ and $\eta = O\bigl(\frac{\lambda_0H^2}{n^2}\bigr)$.

The two regimes differ: the fully connected bounds carry factors exponential in the depth, while the residual bounds are polynomial in $H$.

## Expansion

Write the dynamics of the predictions $u(k)$ as $u(k+1) - u(k) \approx -\eta G(k)(u(k) - y)$ with the Gram matrix $G(k)$ of the gradients with respect to the trained layers. At initialization, $G(0)$ concentrates around a limiting kernel whose least eigenvalue is positive by an analyticity argument; over-parameterization implies that the weights move little during training, which keeps $G(k)$ within $\lambda_0/4$ of $G(0)$ and gives linear convergence. For fully connected networks, perturbations amplify through layers by factors exponential in depth, which forces width exponential in $H$; the $1/H$ scaling of residual blocks keeps the amplification polynomial.

Key unstated prerequisites needed before this node is ready for formalization:

- Gram-matrix (neural tangent kernel) dynamics of gradient descent and its stability under small weight movement.
- Positive definiteness of the limiting Gram matrix for analytic non-polynomial activations.
- Layer-wise perturbation bounds for fully connected and residual architectures.

## Depends on

- [NTK constancy during training and global convergence of wide networks](ntk-constancy-during-training.md)

## Proof depends on

- [NTK constancy during training and global convergence of wide networks](ntk-constancy-during-training.md)
- [GD on overparameterized two-layer ReLU networks reaches zero training loss (Du et al.)](../../../gd-on-overparameterized-two-layer-relu-networks-reaches-zero.md)

## Sources

- S. S. Du, J. D. Lee, H. Li, L. Wang and X. Zhai, "Gradient descent finds global minima of deep neural networks", Proceedings of the 36th International Conference on Machine Learning (ICML 2019), PMLR 97, 1675–1685, [proceedings.mlr.press](https://proceedings.mlr.press/v97/du19c.html) (Conditions 3.1 and 3.2 on the activation; the architectures (2) and (3) in Section 3; Theorem 5.1 for fully connected networks and Theorem 6.1 for residual networks).
