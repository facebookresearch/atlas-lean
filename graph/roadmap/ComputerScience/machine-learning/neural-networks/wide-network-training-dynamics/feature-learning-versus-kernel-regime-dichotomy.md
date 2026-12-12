# Dynamical dichotomy of abc-parametrizations of wide networks

For wide multilayer perceptrons trained by SGD, every nontrivial stable abc-parametrization either learns features or evolves as kernel gradient descent in the infinite-width limit, never both, according to the sign of one explicit exponent.

**Theorem (dynamical dichotomy of abc-parametrizations).** Consider an MLP of depth $L$ and width $n$, $h^1 = W^1 \xi$, $x^l = \phi(h^l)$, $h^{l+1} = W^{l+1} x^l$ for $l < L$, and $f(\xi) = W^{L+1} x^L$, where $\phi$ is $\tanh$ or $\sigma$-gelu for a sufficiently small $\sigma > 0$. An abc-parametrization is given by numbers $\{a_l, b_l\}_{l \le L+1} \cup \{c\}$: weights are $W^l = n^{-a_l} w^l$ with trainable $w^l_{\alpha\beta} \sim N(0, n^{-2 b_l})$, and SGD uses learning rate $\eta n^{-c}$. Define

$$
r = \min\bigl( a_{L+1} + b_{L+1}, \, 2 a_{L+1} + c \bigr) + c - 1 + \min_{1 \le l \le L} \bigl[ 2 a_l + \mathbf{1}(l = 1) \bigr].
$$

1. (Stability.) The parametrization is stable, meaning preactivations and activations have $\Theta(1)$ coordinates at initialization and they and the output stay $O(1)$ during training as $n \to \infty$, if and only if $a_1 + b_1 = 0$, $a_l + b_l = \frac12$ for $2 \le l \le L$, $a_{L+1} + b_{L+1} \ge \frac12$, $r \ge 0$, $2 a_{L+1} + c \ge 1$ and $a_{L+1} + b_{L+1} + r \ge 1$.
2. (Nontriviality.) A stable parametrization is nontrivial, meaning the function changes during training in the limit, if and only if $a_{L+1} + b_{L+1} + r = 1$ or $2 a_{L+1} + c = 1$.
3. (Feature learning.) A nontrivial stable parametrization admits feature learning, meaning that for some training routine, step $t \ge 1$ and input $\xi$ the change $\Delta x^L_t(\xi)$ has $\Omega(1)$ coordinates as $n \to \infty$, if and only if it evolves the feature kernel, if and only if $r = 0$.
4. (Kernel regime.) A nontrivial stable parametrization is in the kernel regime, meaning that there is a positive semidefinite kernel $K$ with $f_{t+1}(\xi) = f_t(\xi) - \eta K(\xi, \xi_t) \mathcal{L}'(f_t(\xi_t), y_t)$ for every training routine, step and input in the limit, if and only if $r > 0$.

Hence, since $r \ge 0$ for stable parametrizations, every nontrivial stable abc-parametrization either admits feature learning or is in the kernel regime, but not both.

## Expansion

The infinite-width limits are computed with the Tensor Programs master theorem, which describes the coordinate distributions of all vectors in a program of matrix multiplications and coordinatewise nonlinearities. The exponent $r$ is the scaling exponent of the feature update, $\Delta x^L_t = \Theta(n^{-r})$, and the classification follows by tracking which terms of the limiting update survive. The assumption on $\phi$ is needed: for linear $\phi$ a one-hidden-layer network trained only in its first layer both learns features and is in the kernel regime. Pages needed: the abc-parametrization and its symmetries, the Tensor Programs master theorem, the stability inequalities, and the feature-kernel evolution criterion.

## Depends on

- [Lazy training and linearization bound under large output scaling](../../supervised-learning/two-layer-neural-networks-and-barron-space/empirical-neural-tangent-kernel/ntk-and-mean-field-scaling-limits/lazy-training-linearization-bound.md)

## Proof depends on

- [Lazy training and linearization bound under large output scaling](../../supervised-learning/two-layer-neural-networks-and-barron-space/empirical-neural-tangent-kernel/ntk-and-mean-field-scaling-limits/lazy-training-linearization-bound.md)

## Sources

- G. Yang and E. J. Hu, *Tensor programs IV: feature learning in infinite-width neural networks*, Proceedings of the 38th International Conference on Machine Learning (ICML 2021), PMLR 139, 11727-11737, 2021; numbering of arXiv:2011.14522v3, Definition 3.2, Theorems 3.3, 3.4, 3.6 and 3.8 and Corollary 3.9. <https://arxiv.org/abs/2011.14522v3>
