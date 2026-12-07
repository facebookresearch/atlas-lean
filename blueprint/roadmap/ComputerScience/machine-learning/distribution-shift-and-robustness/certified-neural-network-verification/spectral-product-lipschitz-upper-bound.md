# Layerwise spectral-norm product bound on neural-network Lipschitz constant

An $L$-layer feedforward neural network with coordinatewise $\beta$-Lipschitz activations has Euclidean Lipschitz constant at most $\beta^{L-1} \prod_{\ell=1}^{L} \|W_\ell\|_2$.

Let $L \ge 1$, let $d_0, d_1, \dots, d_L \ge 1$, let $W_\ell \in \mathbb{R}^{d_\ell \times d_{\ell-1}}$ and $b_\ell \in \mathbb{R}^{d_\ell}$ for $\ell \in \{1, \dots, L\}$, and let $\phi : \mathbb{R} \to \mathbb{R}$ be $\beta$-Lipschitz ($\beta \ge 0$; for instance, any $[\alpha, \beta]$-slope-restricted activation with $0 \le \alpha \le \beta$) applied coordinatewise. Define the $L$-layer feedforward network $f : \mathbb{R}^{d_0} \to \mathbb{R}^{d_L}$ recursively by $x^{(0)} = x$, $x^{(\ell)} = \phi(W_\ell x^{(\ell-1)} + b_\ell)$ for $1 \le \ell \le L - 1$, and $f(x) = W_L x^{(L-1)} + b_L$.

Then for all $x, y \in \mathbb{R}^{d_0}$,

$$
\|f(x) - f(y)\|_2 \le \left(\beta^{L - 1} \prod_{\ell=1}^{L} \|W_\ell\|_2\right) \|x - y\|_2,
$$

where $\|W_\ell\|_2 = \sup_{\|v\|_2 = 1} \|W_\ell v\|_2$ is the Euclidean spectral (operator) norm.

**Proof.** Coordinatewise $\beta$-Lipschitzness gives $\|\phi(u) - \phi(v)\|_2^2 = \sum_i |\phi(u_i) - \phi(v_i)|^2 \le \beta^2 \|u - v\|_2^2$, and the definition of the operator norm yields $\|W_\ell(u - v)\|_2 \le \|W_\ell\|_2 \|u - v\|_2$; iterating over $\ell = 1, \dots, L$ gives the product bound.

## Depends on

- [Slope-restricted activation functions and quadratic sector condition](slope-restricted-activation-sector-condition.md)
- [Feedforward network](../../supervised-learning/backpropagation/net.md)

## Proof depends on

- [Slope-restricted activation functions and quadratic sector condition](slope-restricted-activation-sector-condition.md)

## Sources

- M. Fazlyab, A. Robey, H. Hassani, M. Morari, and G. J. Pappas, *Efficient and accurate estimation of Lipschitz constants for deep neural networks*, Advances in Neural Information Processing Systems 32 (NeurIPS 2019), 11423–11434, Section 2. <https://proceedings.neurips.cc/paper_files/paper/2019/hash/95e1533eb1b20a97777749fb94fdb944-Abstract.html>
- A. Virmaux and K. Scaman, *Lipschitz regularity of deep neural networks: analysis and efficient estimation*, Advances in Neural Information Processing Systems 31 (NeurIPS 2018), 3839–3848, Section 2. <https://proceedings.neurips.cc/paper/2018/hash/d54e99a6c03704e95e6965532dec148b-Abstract.html>
