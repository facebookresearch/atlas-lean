# Implicit max-margin bias of gradient flow on homogeneous networks

For an $L$-positively homogeneous neural network trained with logistic or exponential loss, once gradient flow achieves training loss below $\log 2$, normalized parameters converge in direction to KKT points of the $\ell_2$ max-margin problem.

Let $\Phi(\theta; x)$ be a neural network map that is positively $L$-homogeneous in its parameters $\theta \in \mathbb{R}^p$ for some $L > 0$: $\Phi(c \theta; x) = c^L \Phi(\theta; x)$ for all $c > 0$ and all $x$, and locally Lipschitz (definable in an o-minimal structure, such as ReLU networks without bias or with homogeneous bias parameterization).

Let $S = \{(x_i, y_i)\}_{i=1}^n$ be a binary dataset, let $\mathcal{L}(\theta) = \sum_{i=1}^n \ell(y_i \Phi(\theta; x_i))$ with logistic loss $\ell(z) = \log(1 + e^{-z})$ (or exponential loss $e^{-z}$), and let $\theta(t)$ be a Clarke-subdifferential gradient flow trajectory $\dot{\theta}(t) \in -\partial^\circ \mathcal{L}(\theta(t))$.

Suppose there exists a time $t_0 \ge 0$ such that $\mathcal{L}(\theta(t_0)) < \ell(0)$ (so all training examples are correctly classified at $t_0$). Then:

1. $\mathcal{L}(\theta(t)) \to 0$ and $\|\theta(t)\|_2 \to +\infty$ as $t \to +\infty$;
2. the smoothed normalized margin is nondecreasing for $t \ge t_0$;
3. every limit point $\bar{\theta}$ of $\theta(t) / \|\theta(t)\|_2$ as $t \to +\infty$ is, up to positive rescaling, a Karush–Kuhn–Tucker (KKT) point of the nonconvex minimum-norm margin problem

    $$
    \min_{\theta \in \mathbb{R}^p} \frac{1}{2} \|\theta\|_2^2 \quad \text{subject to} \quad y_i \Phi(\theta; x_i) \ge 1 \;\; (i = 1, \dots, n).
    $$

## Depends on

- [Gradient flow for empirical logistic loss](gradient-flow-for-empirical-logistic-loss.md)

## Proof depends on

- [Gradient flow for empirical logistic loss](gradient-flow-for-empirical-logistic-loss.md)
- [Implicit bias of GD on separable logistic regression](../implicit-bias-of-gd-on-separable-logistic-regression.md)

## Expansion

A complete expansion formalizes three key steps of Lyu and Li (2020):

1. **Euler's homogeneous function theorem for Clarke subdifferentials.** Establish $\langle \theta, g \rangle = L \Phi(\theta; x)$ for every $g \in \partial^\circ_\theta \Phi(\theta; x)$ and deduce, with the margins $z_i = y_i \Phi(\theta; x_i)$, the radial identity $\langle \theta, \dot{\theta} \rangle = L \sum_i (-\ell'(z_i)) z_i$ for almost every $t$.
2. **Monotonicity of the smoothed normalized margin.** Define the smoothed margin $\tilde{\gamma} = \ell^{-1}(\mathcal{L}(\theta)) / \|\theta\|^L$ and prove $\frac{d}{dt} \log \tilde{\gamma}(\theta(t)) \ge 0$ for $t \ge t_0$ via the Cauchy–Schwarz inequality on radial versus tangential velocity.
3. **Approximate KKT convergence.** Show that along any subsequence where the alignment between $\theta(t)$ and $\dot{\theta}(t)$ approaches $1$, the normalized loss weights form valid dual multipliers certifying a KKT point of the minimum-norm margin problem.

## Sources

- K. Lyu and J. Li, *Gradient descent maximizes the margin of homogeneous neural networks*, Eighth International Conference on Learning Representations (ICLR 2020), Theorems 4.1 and 4.4. <https://openreview.net/forum?id=SJeLIgBKPS>
