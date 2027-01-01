# Directional convergence and alignment for homogeneous networks

For gradient flow on homogeneous networks whose predictions have locally Lipschitz gradients in the parameters, once the sum of the exponential or logistic losses over the data is below the loss $\ell(0)$ of a single example at zero margin, the negative gradient aligns with the parameters: the angle between them tends to zero.

**Theorem (gradient alignment).** Let $\Phi(x; W)$ be a prediction with parameters $W \in \mathbb{R}^k$ such that, for each fixed $x$, $W \mapsto \Phi(x; W)$ is locally Lipschitz, $L$-positively homogeneous for some $L > 0$ ($\Phi(x; cW) = c^L \Phi(x; W)$ for $c \ge 0$), and definable in an o-minimal structure containing the exponential function. Given data $(x_i, y_i)_{i \le n}$, put $p_i(W) = y_i \Phi(x_i; W)$, let $\ell$ be the exponential loss $\ell(z) = e^{-z}$ or the logistic loss $\ell(z) = \ln(1 + e^{-z})$, and let

$$
\mathcal{L}(W) = \sum_{i=1}^n \ell\bigl( p_i(W) \bigr)
$$

be the unnormalized empirical risk. Let $W_t$ be a gradient flow, an arc with $\frac{d}{dt} W_t \in -\partial \mathcal{L}(W_t)$ for almost every $t \ge 0$, from $W_0$ with $\mathcal{L}(W_0) < \ell(0)$, that is, below $1$ for the exponential and below $\ln 2$ for the logistic loss, which forces all margins $p_i(W_0)$ to be positive. If every $p_i$ has a locally Lipschitz gradient, then $-\nabla \mathcal{L}(W_t)$ and $W_t$ converge to the same direction: the angle between them tends to zero. If every $p_i$ is twice continuously differentiable, the angle between them tends to zero without the definability assumption too.

In the definable setting $W_t / \|W_t\|$ also converges, so the limit direction exists; alignment alone does not give this. This directional convergence, and the identification of the limit as a direction satisfying the KKT conditions of margin maximization, are background results on implicit bias of homogeneous networks and are not part of this page.

## Expansion

Directional convergence of the normalized flow, which this page takes as background, rests on an unbounded nonsmooth Kurdyka–Łojasiewicz inequality for definable functions applied to the smoothed margin $\alpha(W_t)$, which shows that the curve $W_t / \|W_t\|$ has finite length. Alignment then follows because the smoothed margin is asymptotically $L$-positively homogeneous, so Euler's identity relates $\langle \nabla \alpha(W_t), W_t \rangle$ to $L \alpha(W_t)$, and the finite-length bound forces the component of the gradient orthogonal to $W_t$ to be negligible. Pages needed: the smoothed margin and its monotonicity, Euler's identity for homogeneous functions, the Kurdyka–Łojasiewicz inequality for definable functions, and the finite-length argument.

## Depends on

- [Implicit max-margin bias of gradient flow on homogeneous networks](../../supervised-learning/implicit-regularization-of-sgd-in-linear-models/max-margin-implicit-bias-and-capstone/implicit-bias-homogeneous-neural-networks.md)

## Proof depends on

- [Implicit max-margin bias of gradient flow on homogeneous networks](../../supervised-learning/implicit-regularization-of-sgd-in-linear-models/max-margin-implicit-bias-and-capstone/implicit-bias-homogeneous-neural-networks.md)

## Sources

- Z. Ji and M. Telgarsky, *Directional convergence and alignment in deep learning*, Advances in Neural Information Processing Systems 33 (NeurIPS 2020), 2020; numbering of arXiv:2006.06657v2, Theorem 4.1, with Assumptions 2.1 and 2.3. <https://arxiv.org/abs/2006.06657v2>
