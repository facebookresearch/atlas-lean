# NTK constancy during training and global convergence of wide networks

In the wide two-layer ReLU NTK regime on square loss, the empirical Gram matrix stays close to its initialization along gradient flow, yielding exponential convergence to zero training loss when $\lambda_{\min}(H^\infty) > 0$.

Consider a two-layer ReLU network in NTK scaling with fixed i.i.d. uniform signs $a_r \in \{\pm 1\}$ and i.i.d. Gaussian hidden weights $w_1(0), \dots, w_m(0) \sim \mathcal{N}(0, I_d)$, independent of the signs:

$$
f_\theta(x) = \frac{1}{\sqrt{m}} \sum_{r=1}^{m} a_r \sigma(\langle w_r, x \rangle), \qquad \mathcal{L}(\theta) = \frac{1}{2} \sum_{i=1}^{n} \bigl(f_\theta(x_i) - y_i\bigr)^2,
$$

trained by gradient flow on $n \ge 1$ pairs $(x_i, y_i)$ with $\|x_i\|_2 = 1$, and bounded labels $|y_i| \le C$ (for a constant $C > 0$).

Let $H^\infty \in \mathbb{R}^{n \times n}$ denote the limiting Gram matrix

$$
H^\infty_{ij} = \mathbb{E}_{w \sim \mathcal{N}(0, I_d)}\Bigl[\langle x_i, x_j \rangle \, \mathbf{1}\{\langle w, x_i \rangle \ge 0,\, \langle w, x_j \rangle \ge 0\}\Bigr],
$$

with strictly positive minimum eigenvalue $\lambda_0 = \lambda_{\min}(H^\infty) > 0$. This holds, for instance, when no two inputs are parallel.

For every $\delta \in (0, 1)$, if the width satisfies $m = \Omega\bigl(n^6 / (\lambda_0^4 \delta^3)\bigr)$ (with implied constant depending on $C$), then with probability at least $1 - \delta$ over initialization:

1. **Kernel stability.** The empirical Gram matrix $H(t)$ stays close to $H^\infty$ with $\lambda_{\min}(H(t)) \ge \lambda_0 / 2$ for all $t \ge 0$.
2. **Exponential convergence.** The training square loss satisfies

    $$
    \mathcal{L}(\theta(t)) \le e^{-\lambda_0 t} \mathcal{L}(\theta(0)) \qquad \text{for all } t \ge 0.
    $$

## Depends on

- [Empirical neural tangent kernel](../ntk.md)
- [Gradient-flow identity for the neural tangent kernel](../gradient-flow-identity.md)
- [Square loss of a parametrized map](../sq-loss.md)
- [Infinite-width limit of the neural tangent kernel](infinite-width-ntk-limit.md)

## Proof depends on


- [Empirical neural tangent kernel](../ntk.md)
- [Gradient-flow identity for the neural tangent kernel](../gradient-flow-identity.md)
- [One gradient-descent step: NTK prediction with remainder](../one-step-gd-remainder.md)
- [Square loss of a parametrized map](../sq-loss.md)
- [Local PL condition for overparameterized nonlinear systems](../../../regularized-loss-minimization-and-sgd/nonconvex-optimization-and-landscapes/overparameterized-nonlinear-least-squares-pl.md)
- [Infinite-width limit of the neural tangent kernel](infinite-width-ntk-limit.md)
- [Concentration of one ReLU Gram entry at initialization](relu-gram-entry-concentration.md)
- [Uniform perturbation bound for the ReLU Gram matrix](relu-gram-uniform-perturbation.md)
- [Residual decay under a uniform spectral gap](ntk-residual-decay-under-gap.md)
- [Hidden-weight displacement under a ReLU Gram spectral gap](relu-weight-displacement-under-gap.md)

## Expansion

1. **Initialization concentration.** Apply the fixed-entry Hoeffding estimate with failure probability $\delta/(2n^2)$, take a union bound over all $n^2$ entries, and pass to the Frobenius norm. This must give $\|H(0)-H^\infty\|_F\le\lambda_0/4$ with probability at least $1-\delta/2$ at width of order $n^2\lambda_0^{-2}\log(2n^2/\delta)$, and hence $\lambda_{\min}(H(0))\ge 3\lambda_0/4$.
2. **Spectral gap throughout the weight ball.** The uniform perturbation estimate bounds the operator-norm change by a constant times $n^2R/\eta$ at failure probability $\eta$. Combine it with initialization concentration and choose $R\le c\delta\lambda_0/n^2$ with a sufficiently small absolute constant $c$ and an allocated failure probability proportional to $\delta$. This must give $\|H(W)-H(0)\|_{\mathrm{op}}<\lambda_0/4$ and $\lambda_{\min}(H(W))>\lambda_0/2$ simultaneously for all weights in the ball.
3. **All-time bootstrap.** The finite-interval decay and displacement estimates apply while the spectral gap holds. Bound the initial squared residual by a constant times $n/\delta$ on a high-probability event, and combine the failure probabilities and width estimates so that $2\sqrt{n/m}\,\|r(0)\|_2/\lambda_0<R$. Use continuity of the hidden weights and the uniform spectral gap on the closed ball to rule out a first time at which a weight reaches radius $R$. This extends the Gram bound and exponential residual decay to every $t\ge 0$.

## Sources

- S. S. Du, X. Zhai, B. Póczos, and A. Singh, *Gradient descent provably optimizes over-parameterized neural networks*, Seventh International Conference on Learning Representations (ICLR 2019), Theorem 3.2. <https://arxiv.org/abs/1810.02054>
- A. Jacot, F. Gabriel, and C. Hongler, *Neural tangent kernel: convergence and generalization in neural networks*, Advances in Neural Information Processing Systems 31 (NeurIPS 2018), Theorem 2 (smooth twice-differentiable activation infinite-width constancy). <https://proceedings.neurips.cc/paper/2018/hash/5a4be1fa34e62bb8a6ec6b91d2462f5a-Abstract.html>
