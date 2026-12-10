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

## Expansion

A complete expansion formalizes the bootstrap stability loop of Du et al. (2019):

1. **Initialization concentration.** Apply Hoeffding's inequality and a union bound over $n^2$ pairs to show $\|H(0) - H^\infty\|_F \le \lambda_0 / 4$ with probability $1 - \delta/2$ when $m = \Omega(n^2 \lambda_0^{-2} \log(n/\delta))$.
2. **Weight-perturbation sensitivity of the ReLU Gram matrix.** Show that if every hidden weight satisfies $\|w_r(t) - w_r(0)\|_2 \le R$, with $R \le c \delta \lambda_0 / n^2$ for a small absolute constant $c$, then with probability at least $1 - \delta$ the Gram perturbation is at most a constant times $n^2 R / \delta$, giving $\|H(t) - H(0)\|_2 < \lambda_0 / 4$ and $\lambda_{\min}(H(t)) > \lambda_0 / 2$.
3. **Closed bootstrap via exponential residual decay.** Combine the empirical NTK residual decay $\frac{d}{dt} \|r(t)\|_2^2 \le -\lambda_0 \|r(t)\|_2^2$ (for $r(t) = f(\theta(t)) - y$) with the per-neuron displacement bound $\|w_r(t) - w_r(0)\|_2 < R$ (of order $\sqrt{n/m}/\lambda_0$) to prove the ball is never exited.

## Sources

- S. S. Du, X. Zhai, B. Póczos, and A. Singh, *Gradient descent provably optimizes over-parameterized neural networks*, Seventh International Conference on Learning Representations (ICLR 2019), Theorem 3.2. <https://arxiv.org/abs/1810.02054>
- A. Jacot, F. Gabriel, and C. Hongler, *Neural tangent kernel: convergence and generalization in neural networks*, Advances in Neural Information Processing Systems 31 (NeurIPS 2018), Theorem 2 (smooth twice-differentiable activation infinite-width constancy). <https://proceedings.neurips.cc/paper/2018/hash/5a4be1fa34e62bb8a6ec6b91d2462f5a-Abstract.html>
