# Transformers are universal approximators of sequence-to-sequence functions

Transformers with two one-dimensional attention heads and width-four feedforward layers approximate every continuous permutation-equivariant sequence map, and with a learned positional encoding every continuous sequence map, in Lp on compact sets.

**Theorem (transformers are universal sequence-to-sequence approximators).** Let $d, n \ge 1$ and $1 \le p < \infty$. Let $\mathcal{T}$ be the class of maps $\mathbb{R}^{d \times n} \to \mathbb{R}^{d \times n}$ computed by compositions of transformer blocks $Z \mapsto Z + \operatorname{Attn}(Z)$ and $Z \mapsto Z + W_2 \operatorname{ReLU}(W_1 Z + b_1 \mathbf{1}^\top) + b_2 \mathbf{1}^\top$, using two attention heads of size one and feedforward width four, without positional encoding. For $f, g : \mathbb{R}^{d \times n} \to \mathbb{R}^{d \times n}$ and compact $\mathcal{D}$ let $d_p(f, g) = \bigl( \int_{\mathcal{D}} \|f(X) - g(X)\|_p^p \, dX \bigr)^{1/p}$, with $\|\cdot\|_p$ the entrywise norm.

1. For every continuous permutation-equivariant $f$ with compact support and every $\varepsilon > 0$ there is $g \in \mathcal{T}$ with $d_p(f, g) \le \varepsilon$.
2. For every continuous $f$ with compact support and every $\varepsilon > 0$ there are $g \in \mathcal{T}$ and a positional encoding $E \in \mathbb{R}^{d \times n}$ such that the map $X \mapsto g(X + E)$ satisfies $d_p(f, g(\cdot + E)) \le \varepsilon$.

## Expansion

The proof first approximates the target by a piecewise-constant function on a grid, then shows that feedforward blocks quantize the input to the grid, a stack of attention layers acts as a contextual mapping that assigns distinct codes to distinct quantized sequences up to permutation (with the positional encoding breaking the permutation symmetry in item 2), and final feedforward blocks map codes to target values. The hardmax-to-softmax and step-to-ReLU replacements cost an arbitrarily small $L^p$ error. Pages needed: piecewise-constant approximation in $L^p$, the quantization layer, the contextual-mapping construction, and the softmax approximation of hardmax.

## Depends on

- [Self-attention is permutation-equivariant](../../attention-and-low-rank-adaptation/softmax-attention-basics/attn-perm.md)

## Proof depends on

- [Self-attention is permutation-equivariant](../../attention-and-low-rank-adaptation/softmax-attention-basics/attn-perm.md)

## Sources

- C. Yun, S. Bhojanapalli, A. S. Rawat, S. J. Reddi and S. Kumar, *Are transformers universal approximators of sequence-to-sequence functions?*, International Conference on Learning Representations (ICLR 2020), 2020; numbering of arXiv:1912.10077v2, Theorems 2 and 3. <https://arxiv.org/abs/1912.10077v2>
