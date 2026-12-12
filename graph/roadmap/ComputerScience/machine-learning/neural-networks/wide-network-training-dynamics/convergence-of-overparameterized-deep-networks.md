# Global convergence of overparameterized deep ReLU networks

Gradient descent and stochastic gradient descent from random initialization drive the training loss of a sufficiently wide deep ReLU network to zero in polynomially many iterations.

**Theorem (global convergence of overparameterized deep networks).** Let $x_1, \dots, x_n \in \mathbb{R}^d$ satisfy $\|x_i\| = 1$ and $(x_i)_d = 1/\sqrt 2$ (any unit-norm data can be brought to this form by appending a coordinate and rescaling), with $\|x_i - x_j\| \ge \delta > 0$ for $i \ne j$, and let the targets $y^*_i \in \mathbb{R}^d$ satisfy $\|y^*_i\| \le C_y$ for a constant $C_y$; the polynomials below may depend on $C_y$, and for targets of norm up to $\Omega$ they grow polynomially in $\Omega$. Input and output dimension are both $d$. Consider the fully connected ReLU network of depth $L$ and width $m$

$$
F(x; \overrightarrow{W}) = B \, \sigma\bigl( W_L \cdots \sigma( W_1 \, \sigma(A x) ) \bigr), \qquad A \in \mathbb{R}^{m \times d}, \ W_\ell \in \mathbb{R}^{m \times m}, \ B \in \mathbb{R}^{d \times m},
$$

at random initialization in the sense that $[W_\ell]_{ij} \sim N(0, 2/m)$, $A_{ij} \sim N(0, 2/m)$ and $B_{ij} \sim N(0, 1/d)$, all independent, with only $\overrightarrow{W} = (W_1, \dots, W_L)$ trained on $F(\overrightarrow{W}) = \frac12 \sum_{i=1}^n \|F(x_i; \overrightarrow{W}) - y^*_i\|^2$. Assume $\delta \le O(1/L)$. For every $\varepsilon \in (0, \frac12]$, if $m \ge \widetilde\Omega\bigl( \operatorname{poly}(n, L, \delta^{-1}) \cdot d \bigr)$ for a sufficiently large polynomial, then with probability at least $1 - e^{-\Omega(\log^2 m)}$ over the initialization:

1. gradient descent with step size $\eta = \Theta\bigl( d \delta / (\operatorname{poly}(n, L) \, m) \bigr)$ reaches $F(\overrightarrow{W}^{(T)}) \le \varepsilon$ within

$$
T = \Theta\Bigl( \frac{\operatorname{poly}(n, L)}{\delta^2} \log \frac{1}{\varepsilon} \Bigr)
$$

iterations;
2. stochastic gradient descent with minibatches of $b \in [n]$ samples, step size $\eta = \Theta\bigl( b \delta d / (\operatorname{poly}(n, L) \, m \log^2 m) \bigr)$ and a width condition with an extra factor $b$ reaches the same accuracy within $T = \Theta\bigl( \operatorname{poly}(n, L) \log^2 m \cdot \delta^{-2} b^{-1} \log(1/\varepsilon) \bigr)$ iterations.

## Expansion

The proof shows that, near a random initialization, the loss has no bad critical points: the gradient norm is bounded below by a multiple of the loss (a gradient-dominance inequality), and the loss is semi-smooth so that small steps decrease it. Both properties come from random-matrix bounds on the forward and backward signals that remain stable in a neighborhood of radius $\operatorname{poly}(n, L)^{-1}$ around initialization; the variances $2/m$ for the hidden and input layers keep the activations of order one, and $1/d$ for the output layer normalizes the output. Pages needed: forward stability of activations under perturbation, backward stability of gradients, the gradient lower bound, the semi-smoothness inequality, and the descent recursion.

## Depends on

- [NTK constancy during training and global convergence of wide networks](../../supervised-learning/two-layer-neural-networks-and-barron-space/empirical-neural-tangent-kernel/ntk-and-mean-field-scaling-limits/ntk-constancy-during-training.md)

## Proof depends on

- [NTK constancy during training and global convergence of wide networks](../../supervised-learning/two-layer-neural-networks-and-barron-space/empirical-neural-tangent-kernel/ntk-and-mean-field-scaling-limits/ntk-constancy-during-training.md)

## Sources

- Z. Allen-Zhu, Y. Li and Z. Song, *A convergence theory for deep learning via over-parameterization*, Proceedings of the 36th International Conference on Machine Learning (ICML 2019), PMLR 97, 242-252, 2019; numbering of arXiv:1811.03962v5, Definition 2.3, Assumption 2.4 and Theorems 1 and 2. <https://arxiv.org/abs/1811.03962v5>
