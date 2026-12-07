# Slope-restricted activation functions and quadratic sector condition

A scalar activation function $\phi : \mathbb{R} \to \mathbb{R}$ is slope-restricted on $[\alpha, \beta]$ if every difference quotient lies in $[\alpha, \beta]$, equivalently satisfying a homogeneous incremental quadratic inequality.

Let $0 \le \alpha \le \beta < \infty$ be real constants. A scalar function $\phi : \mathbb{R} \to \mathbb{R}$ is **slope-restricted on $[\alpha, \beta]$** if for all distinct $x, y \in \mathbb{R}$,

$$
\alpha \le \frac{\phi(x) - \phi(y)}{x - y} \le \beta.
$$

Multiplying through by $(x - y)^2 \ge 0$ shows that this is equivalent to the **incremental quadratic sector inequality** holding for all $x, y \in \mathbb{R}$ (including $x = y$):

$$
\bigl(\phi(x) - \phi(y) - \alpha(x - y)\bigr)\bigl(\beta(x - y) - (\phi(x) - \phi(y))\bigr) \ge 0,
$$

or in $2 \times 2$ matrix form,

$$
\begin{bmatrix} x - y \\ \phi(x) - \phi(y) \end{bmatrix}^\top \begin{bmatrix} -2\alpha\beta & \alpha + \beta \\ \alpha + \beta & -2 \end{bmatrix} \begin{bmatrix} x - y \\ \phi(x) - \phi(y) \end{bmatrix} \ge 0.
$$

Standard activations satisfy this condition with $[\alpha, \beta] = [0, 1]$ for $\operatorname{ReLU}$ and $\tanh$, $[0, 1/4]$ for the logistic sigmoid, and $[a, 1]$ for leaky ReLU with slope $a \in [0, 1]$.

## Depends on

- [Feedforward network](../../supervised-learning/backpropagation/net.md)

## Proof depends on

- [Feedforward network](../../supervised-learning/backpropagation/net.md)

## Sources

- M. Fazlyab, A. Robey, H. Hassani, M. Morari, and G. J. Pappas, *Efficient and accurate estimation of Lipschitz constants for deep neural networks*, Advances in Neural Information Processing Systems 32 (NeurIPS 2019), 11423–11434, Definition 1. <https://proceedings.neurips.cc/paper_files/paper/2019/hash/95e1533eb1b20a97777749fb94fdb944-Abstract.html>
