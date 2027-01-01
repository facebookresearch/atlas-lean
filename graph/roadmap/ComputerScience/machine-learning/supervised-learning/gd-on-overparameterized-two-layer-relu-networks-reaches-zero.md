# GD on overparameterized two-layer ReLU networks reaches zero training loss (Du et al.)

Consider a two-layer ReLU network $f(x) = \frac{1}{\sqrt m} \sum_{r=1}^m a_r \max(0, \langle w_r, x \rangle)$ in which only
the first-layer weights $w_r$ are trained. The initial weights $w_r(0)$ are independent standard Gaussian vectors, and
the signs $a_r \in \{\pm 1\}$ are independent uniform Rademacher variables, independent of all the initial Gaussian
weights, and stay fixed. The training loss is the half-sum squared loss $\frac12\sum_{i=1}^n (f(x_i) - y_i)^2$ on $n$
training points with $\lVert x_i \rVert = 1$, $\lvert y_i \rvert$ bounded and
no two inputs parallel, so that the limiting Gram matrix $H^\infty$ has $\lambda_0 = \lambda_{\min}(H^\infty) > 0$. Let
$0 < \delta < 1$, let $c$ be sufficiently large and let $c' > 0$ be sufficiently small, depending only on the bound on
the labels. If $m \ge c\, n^6/(\lambda_0^4 \delta^3)$ and gradient descent uses step size $\eta = c' \lambda_0 / n^2$, then with
probability at least $1 - \delta$ over the initialization the training loss after $t$ steps is at most
$(1 - \eta\lambda_0/2)^t$ times its initial value, for every integer $t \ge 0$ (Du
et al., Theorem 4.1). This is a theorem about this model, not a general
convergence result for deep learning.

## Depends on

- [Two-layer ReLU network](two-layer-neural-networks-and-barron-space/two-layer-re-lu.md)
- [Gaussian population tangent Gram matrix for two-layer ReLU](gaussian-relu-tangent-gram.md)

## Proof depends on

- [Empirical tangent Gram matrix for a two-layer ReLU network](empirical-relu-tangent-gram.md)
- [Tangent Gram decomposition of a two-layer ReLU gradient step](relu-kernel-prediction-step.md)

## Sources

- Gradient Descent Provably Optimizes Over-parameterized Neural Networks (Du, Zhai, Poczos, Singh, ICLR 2019; arXiv:1810.02054) — arXiv / ICLR: Theorem 3.1 ($\lambda_0 > 0$ when no two inputs are parallel) and Theorem 4.1 ($m = \Omega(n^6/(\lambda_0^4\delta^3))$, $\eta = O(\lambda_0/n^2)$, linear convergence with factor $1 - \eta\lambda_0/2$). <https://arxiv.org/abs/1810.02054>
