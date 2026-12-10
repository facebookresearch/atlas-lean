# Diagonal incremental quadratic constraint for coordinatewise slope-restricted activations

For a vector activation $\phi : \mathbb{R}^N \to \mathbb{R}^N$ that applies one scalar function, slope-restricted on $[\alpha, \beta]$, to every coordinate, every nonnegative diagonal multiplier matrix $T = \operatorname{diag}(\lambda_1, \dots, \lambda_N) \succeq 0$ defines a valid incremental quadratic constraint.

Let $N \ge 1$ and $0 \le \alpha < \beta < \infty$, let $\varphi : \mathbb{R} \to \mathbb{R}$ be slope-restricted on $[\alpha, \beta]$, let $\phi(x) = (\varphi(x_1), \dots, \varphi(x_N))$, and let $T = \operatorname{diag}(\lambda_1, \dots, \lambda_N)$ with $\lambda_i \ge 0$ for all $i \in \{1, \dots, N\}$.

Then for all $x, y \in \mathbb{R}^N$,

$$
\begin{bmatrix} x - y \\ \phi(x) - \phi(y) \end{bmatrix}^\top \begin{bmatrix} -2\alpha\beta\, T & (\alpha + \beta)\, T \\ (\alpha + \beta)\, T & -2\, T \end{bmatrix} \begin{bmatrix} x - y \\ \phi(x) - \phi(y) \end{bmatrix} \ge 0.
$$

**Proof.** Expanding the block quadratic form gives $2 \sum_{i=1}^{N} \lambda_i \bigl(\varphi(x_i) - \varphi(y_i) - \alpha(x_i - y_i)\bigr)\bigl(\beta(x_i - y_i) - (\varphi(x_i) - \varphi(y_i))\bigr)$. Each summand is nonnegative because $\lambda_i \ge 0$ and $\varphi$ is slope-restricted on $[\alpha, \beta]$.

## Depends on

- [Slope-restricted activation functions and quadratic sector condition](slope-restricted-activation-sector-condition.md)

## Proof depends on

- [Slope-restricted activation functions and quadratic sector condition](slope-restricted-activation-sector-condition.md)

## Sources

- M. Fazlyab, A. Robey, H. Hassani, M. Morari, and G. J. Pappas, *Efficient and accurate estimation of Lipschitz constants for deep neural networks*, Advances in Neural Information Processing Systems 32 (NeurIPS 2019), 11423–11434, Section 3 (diagonal neuron multipliers). <https://proceedings.neurips.cc/paper_files/paper/2019/hash/95e1533eb1b20a97777749fb94fdb944-Abstract.html>
