# Global convergence of overparameterized deep ReLU networks

Gradient descent and stochastic gradient descent from random initialization bring the training loss of a sufficiently wide deep ReLU network below any given positive tolerance in polynomially many iterations.

**Theorem (global convergence of overparameterized deep networks).** Let $x_1, \dots, x_n \in \mathbb{R}^d$ satisfy $\|x_i\| = 1$ and $(x_i)_d = 1/\sqrt 2$ (any unit-norm data can be brought to this form by appending a coordinate and rescaling), with $\|x_i - x_j\| \ge \delta > 0$ for $i \ne j$, and let the targets $y^*_i \in \mathbb{R}^d$ satisfy $\|y^*_i\| \le C_y$ for a constant $C_y$; the polynomials below may depend on $C_y$, and for targets of norm up to $\Omega$ they grow polynomially in $\Omega$. Input and output dimension are both $d$. Consider the fully connected ReLU network of depth $L$ and width $m$

$$
F(x; \overrightarrow{W}) = B \, \sigma\bigl( W_L \cdots \sigma( W_1 \, \sigma(A x) ) \bigr), \qquad A \in \mathbb{R}^{m \times d}, \ W_\ell \in \mathbb{R}^{m \times m}, \ B \in \mathbb{R}^{d \times m},
$$

at random initialization in the sense that $[W_\ell]_{ij} \sim N(0, 2/m)$, $A_{ij} \sim N(0, 2/m)$ and $B_{ij} \sim N(0, 1/d)$, all independent, with only $\overrightarrow{W} = (W_1, \dots, W_L)$ trained on $F(\overrightarrow{W}) = \frac12 \sum_{i=1}^n \|F(x_i; \overrightarrow{W}) - y^*_i\|^2$. Assume $\delta \le O(1/L)$. For every $\varepsilon \in (0, \frac12]$, if $m \ge \widetilde\Omega\bigl( \operatorname{poly}(n, L, \delta^{-1}) \cdot d \bigr)$ for a sufficiently large polynomial, then with probability at least $1 - e^{-\Omega(\log^2 m)}$, over the initialization in item 1 and over the initialization and the random minibatches in item 2:

1. gradient descent with step size $\eta = \Theta\bigl( d \delta / (\operatorname{poly}(n, L) \, m) \bigr)$ reaches $F(\overrightarrow{W}^{(T)}) \le \varepsilon$ within

$$
T = \Theta\Bigl( \frac{\operatorname{poly}(n, L)}{\delta^2} \log \frac{F_0}{\varepsilon} \Bigr), \qquad F_0 = \max\bigl\{ 1, F(\overrightarrow{W}^{(0)}) \bigr\},
$$

iterations;
2. stochastic gradient descent with minibatches drawn afresh at each step, uniformly among the sets of $b \in [n]$ samples, step size $\eta = \Theta\bigl( b \delta d / (\operatorname{poly}(n, L) \, m \log^2 m) \bigr)$ and a width condition with an extra factor $b$ reaches the same accuracy within $T = \Theta\bigl( \operatorname{poly}(n, L) \log^2 m \cdot \delta^{-2} b^{-1} \log(F_0/\varepsilon) \bigr)$ iterations.

The bounds measure progress relative to the initial loss. Full-batch descent gives geometric contraction; the stochastic bound controls progress over a run, not a decrease at every step. With the probability above, $F(\overrightarrow{W}^{(0)}) \le C n (1 + C_y^2 + \log^2 m)$ for a universal constant $C$, so $\log(F_0/\varepsilon)$ is larger than $\log(1/\varepsilon)$ by at most $O\bigl( \log(n (1 + C_y^2)) + \log\log m \bigr)$. A bound on the initial loss that doesn't depend on $m$ can't hold with this probability for all large $m$: for fixed $n$, $d$, $L$ and data the initial outputs converge in law to nondegenerate Gaussian vectors as $m \to \infty$.

## Expansion

The proof shows that, near a random initialization, the loss has no bad critical points: the squared gradient norm is bounded below by a multiple of the loss (a gradient-dominance inequality), and the loss is semi-smooth, which gives contraction by a fixed factor for a suitable full-gradient step. For random minibatches one also needs a probabilistic bound on the accumulated fluctuations, because a single stochastic step can increase the total loss. The number of steps is then determined by the ratio of the initial loss to the tolerance. Gradient dominance and semi-smoothness come from random-matrix bounds on the forward and backward signals that remain stable in a neighborhood of radius $\operatorname{poly}(n, L)^{-1}$ around initialization; the variances $2/m$ for the hidden and input layers keep the activations of order one, and $1/d$ for the output layer normalizes the output. Pages needed: forward stability of activations under perturbation, backward stability of gradients, the gradient lower bound, the semi-smoothness inequality, and the descent recursion.

## Depends on

- [NTK constancy during training and global convergence of wide networks](../../supervised-learning/two-layer-neural-networks-and-barron-space/empirical-neural-tangent-kernel/ntk-and-mean-field-scaling-limits/ntk-constancy-during-training.md)

## Proof depends on

- [NTK constancy during training and global convergence of wide networks](../../supervised-learning/two-layer-neural-networks-and-barron-space/empirical-neural-tangent-kernel/ntk-and-mean-field-scaling-limits/ntk-constancy-during-training.md)

## Sources

- Z. Allen-Zhu, Y. Li and Z. Song, *A convergence theory for deep learning via over-parameterization*, Proceedings of the 36th International Conference on Machine Learning (ICML 2019), PMLR 97, 242-252, 2019; numbering of arXiv:1811.03962v5, Definition 2.3, Assumption 2.4 and Theorems 1 and 2. <https://arxiv.org/abs/1811.03962v5>
