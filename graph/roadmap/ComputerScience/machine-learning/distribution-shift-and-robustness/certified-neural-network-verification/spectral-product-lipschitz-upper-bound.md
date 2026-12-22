# Layerwise spectral-norm product bound on neural-network Lipschitz constant

An $L$-layer feedforward neural network with a coordinatewise 1-Lipschitz activation has Euclidean Lipschitz constant at most $\prod_{\ell=1}^{L} \|W_\ell\|_2$.

Let $L \in \mathbb{N}$, let $d_0, d_1, \dots, d_L \in \mathbb{N}$ (possibly zero), let $W_\ell \in \mathbb{R}^{d_\ell \times d_{\ell-1}}$ and $b_\ell \in \mathbb{R}^{d_\ell}$ for $\ell \in \{1, \dots, L\}$, and let $\phi : \mathbb{R} \to \mathbb{R}$ be 1-Lipschitz (for instance ReLU, leaky ReLU, softplus, tanh, sigmoid, arctan or softsign) applied coordinatewise. Define the $L$-layer feedforward network $f : \mathbb{R}^{d_0} \to \mathbb{R}^{d_L}$ by $f(x) = x$ when $L = 0$ (where the empty product below is $1$), and when $L \ge 1$ recursively by $x^{(0)} = x$, $x^{(\ell)} = \phi(W_\ell x^{(\ell-1)} + b_\ell)$ for $1 \le \ell \le L - 1$, and $f(x) = W_L x^{(L-1)} + b_L$.

Then for all $x, y \in \mathbb{R}^{d_0}$,

$$
\|f(x) - f(y)\|_2 \le \left(\prod_{\ell=1}^{L} \|W_\ell\|_2\right) \|x - y\|_2,
$$

where $\|W_\ell\|_2 = \sup_{\|v\|_2 \le 1} \|W_\ell v\|_2$ is the Euclidean spectral (operator) norm over the closed unit ball (well defined even when $d_{\ell-1} = 0$).

## Sources

- M. Fazlyab, A. Robey, H. Hassani, M. Morari, and G. J. Pappas, *Efficient and accurate estimation of Lipschitz constants for deep neural networks*, Advances in Neural Information Processing Systems 32 (NeurIPS 2019), 11423–11434, Section 2. <https://proceedings.neurips.cc/paper_files/paper/2019/hash/95e1533eb1b20a97777749fb94fdb944-Abstract.html>
- A. Virmaux and K. Scaman, *Lipschitz regularity of deep neural networks: analysis and efficient estimation*, Advances in Neural Information Processing Systems 31 (NeurIPS 2018), 3839–3848, Proposition 1 (Section 4). <https://proceedings.neurips.cc/paper/2018/hash/d54e99a6c03704e95e6965532dec148b-Abstract.html>

The sources assume positive depth $L \ge 1$ and positive widths; the cases $L = 0$ and zero widths are derived here.
