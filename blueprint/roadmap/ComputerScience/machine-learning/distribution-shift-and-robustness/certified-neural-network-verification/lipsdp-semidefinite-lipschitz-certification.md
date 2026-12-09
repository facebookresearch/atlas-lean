# LipSDP semidefinite certification of neural-network Lipschitz constants

Feasibility of the LipSDP linear matrix inequality with a nonnegative diagonal activation multiplier $T$ certifies a global Euclidean Lipschitz constant $\sqrt{\rho}$ for a feedforward network.

Let $f : \mathbb{R}^{d_0} \to \mathbb{R}^{d_L}$ be an $L$-layer feedforward network ($L \ge 2$) with weight matrices $W_1, \dots, W_L$ and one activation function, slope-restricted on $[\alpha, \beta]$ ($0 \le \alpha < \beta < \infty$), applied coordinatewise in every hidden layer. For the single-hidden-layer case $L = 2$ ($f(x) = W_2 \phi(W_1 x + b_1) + b_2$, $W_1 \in \mathbb{R}^{d_1 \times d_0}$, $W_2 \in \mathbb{R}^{d_2 \times d_1}$), consider the linear matrix inequality in $\rho \ge 0$ and diagonal $T = \operatorname{diag}(\lambda_1, \dots, \lambda_{d_1}) \succeq 0$:

$$
M(\rho, T) = \begin{bmatrix} -2\alpha\beta\, W_1^\top T W_1 - \rho I_{d_0} & (\alpha + \beta)\, W_1^\top T \\ (\alpha + \beta)\, T W_1 & -2\, T + W_2^\top W_2 \end{bmatrix} \preceq 0.
$$

(For general depth $L \ge 2$, let $n = d_1 + \dots + d_{L-1}$, $T = \operatorname{diag}(\lambda_1, \dots, \lambda_n) \succeq 0$, and let $A$ and $B$ be the block matrices of Fazlyab et al. (13), so that $B\mathbf{x} = \phi(A\mathbf{x} + b)$ for the stacked vector $\mathbf{x} = (x^{(0)}, \dots, x^{(L-1)})$; the LMI is $M_L(\rho, T) = \begin{bmatrix} A \\ B \end{bmatrix}^\top \begin{bmatrix} -2\alpha\beta\, T & (\alpha + \beta)\, T \\ (\alpha + \beta)\, T & -2\, T \end{bmatrix} \begin{bmatrix} A \\ B \end{bmatrix} + \operatorname{diag}(-\rho I_{d_0}, 0, \dots, 0, W_L^\top W_L) \preceq 0$.)

Then (Fazlyab et al., NeurIPS 2019, Theorems 1–2):

1. **Soundness of LipSDP.** Whenever $(\rho, T)$ satisfies $M_L(\rho, T) \preceq 0$ with $\rho \ge 0$ and diagonal $T \succeq 0$, the network satisfies $\|f(x) - f(y)\|_2 \le \sqrt{\rho}\, \|x - y\|_2$ for all $x, y \in \mathbb{R}^{d_0}$.

**Proof for $L = 2$.** Set $\Delta x = x - y$ and $\Delta w = \phi(W_1 x + b_1) - \phi(W_1 y + b_1)$. Multiplying $M(\rho, T) \preceq 0$ on left and right by $(\Delta x, \Delta w)$ gives $\|W_2 \Delta w\|_2^2 - \rho \|\Delta x\|_2^2 + \mathrm{IQC}_T(W_1 \Delta x, \Delta w) \le 0$. Since $\mathrm{IQC}_T(W_1 \Delta x, \Delta w) \ge 0$ by the diagonal incremental quadratic constraint, $\|f(x) - f(y)\|_2^2 = \|W_2 \Delta w\|_2^2 \le \rho \|\Delta x\|_2^2$.

## Depends on

- [Diagonal incremental quadratic constraint for coordinatewise slope-restricted activations](incremental-quadratic-constraint-for-activations.md)

## Proof depends on

- [Diagonal incremental quadratic constraint for coordinatewise slope-restricted activations](incremental-quadratic-constraint-for-activations.md)

## Sources

- M. Fazlyab, A. Robey, H. Hassani, M. Morari, and G. J. Pappas, *Efficient and accurate estimation of Lipschitz constants for deep neural networks*, Advances in Neural Information Processing Systems 32 (NeurIPS 2019), 11423–11434, Theorems 1–2 (LipSDP-Neuron). <https://proceedings.neurips.cc/paper_files/paper/2019/hash/95e1533eb1b20a97777749fb94fdb944-Abstract.html>
