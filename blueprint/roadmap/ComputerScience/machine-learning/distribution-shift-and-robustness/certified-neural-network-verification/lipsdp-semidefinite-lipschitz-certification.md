# LipSDP semidefinite certification of neural-network Lipschitz constants

Feasibility of the LipSDP linear matrix inequality with a nonnegative diagonal activation multiplier $T$ certifies a global Euclidean Lipschitz constant $\sqrt{\rho}$ for a feedforward network that is always at least as tight as the spectral-norm product bound.

Let $f : \mathbb{R}^{d_0} \to \mathbb{R}^{d_L}$ be an $L$-layer feedforward network ($L \ge 2$) with weight matrices $W_1, \dots, W_L$ and coordinatewise $[\alpha, \beta]$-slope-restricted activations ($0 \le \alpha \le \beta < \infty$). For the single-hidden-layer case $L = 2$ ($f(x) = W_2 \phi(W_1 x + b_1) + b_2$, $W_1 \in \mathbb{R}^{d_1 \times d_0}$, $W_2 \in \mathbb{R}^{d_2 \times d_1}$), consider the linear matrix inequality in $\rho \ge 0$ and diagonal $T = \operatorname{diag}(\lambda_1, \dots, \lambda_{d_1}) \succeq 0$:

$$
M(\rho, T) = \begin{bmatrix} -2\alpha\beta\, W_1^\top T W_1 - \rho I_{d_0} & (\alpha + \beta)\, W_1^\top T \\ (\alpha + \beta)\, T W_1 & -2\, T + W_2^\top W_2 \end{bmatrix} \preceq 0.
$$

(For general depth $L \ge 2$, stacking all hidden layers into block shift matrices $A$ and $B$ yields the analogous LMI $M_L(\rho, T) = A^\top Q(T) A + B^\top R(\rho) B \preceq 0$ with $T = \operatorname{diag}(T_1, \dots, T_{L-1}) \succeq 0$.)

Then (Fazlyab et al., NeurIPS 2019, Theorems 1–2):

1. **Soundness of LipSDP.** Whenever $(\rho, T)$ satisfies $M_L(\rho, T) \preceq 0$ with $\rho \ge 0$ and diagonal $T \succeq 0$, the network satisfies $\|f(x) - f(y)\|_2 \le \sqrt{\rho}\, \|x - y\|_2$ for all $x, y \in \mathbb{R}^{d_0}$.

2. **Dominance over the spectral product bound.** For $\alpha = 0$ and $\beta > 0$ (such as ReLU), the infimum $\inf\{\sqrt{\rho} : M_L(\rho, T) \preceq 0,\; T \ge 0 \text{ diagonal}\}$ is at most $\beta^{L-1} \prod_{\ell=1}^{L} \|W_\ell\|_2$ (for $L = 2$, taking $T = \|W_2\|_2^2 I_{d_1}$ and $\rho = \beta^2 \|W_1\|_2^2 \|W_2\|_2^2$ is feasible by Schur complement).

**Proof for $L = 2$.** Set $\Delta x = x - y$ and $\Delta w = \phi(W_1 x + b_1) - \phi(W_1 y + b_1)$. Multiplying $M(\rho, T) \preceq 0$ on left and right by $(\Delta x, \Delta w)$ gives $\|W_2 \Delta w\|_2^2 - \rho \|\Delta x\|_2^2 + \mathrm{IQC}_T(W_1 \Delta x, \Delta w) \le 0$. Since $\mathrm{IQC}_T(W_1 \Delta x, \Delta w) \ge 0$ by the diagonal incremental quadratic constraint, $\|f(x) - f(y)\|_2^2 = \|W_2 \Delta w\|_2^2 \le \rho \|\Delta x\|_2^2$.

## Depends on

- [Diagonal incremental quadratic constraint for coordinatewise slope-restricted activations](incremental-quadratic-constraint-for-activations.md)
- [Layerwise spectral-norm product bound on neural-network Lipschitz constant](spectral-product-lipschitz-upper-bound.md)
- [Schur energy identity with a source term (reconstruction form)](../../../../LinearAlgebra/determinants-and-matrix-identities/schur-complements/dot-product-from-blocks-mul-vec-eq-schur.md)

## Proof depends on

- [Diagonal incremental quadratic constraint for coordinatewise slope-restricted activations](incremental-quadratic-constraint-for-activations.md)
- [Layerwise spectral-norm product bound on neural-network Lipschitz constant](spectral-product-lipschitz-upper-bound.md)
- [Schur energy identity with a source term (reconstruction form)](../../../../LinearAlgebra/determinants-and-matrix-identities/schur-complements/dot-product-from-blocks-mul-vec-eq-schur.md)

## Sources

- M. Fazlyab, A. Robey, H. Hassani, M. Morari, and G. J. Pappas, *Efficient and accurate estimation of Lipschitz constants for deep neural networks*, Advances in Neural Information Processing Systems 32 (NeurIPS 2019), 11423–11434, Theorems 1–2 (LipSDP-Neuron). <https://proceedings.neurips.cc/paper_files/paper/2019/hash/95e1533eb1b20a97777749fb94fdb944-Abstract.html>
