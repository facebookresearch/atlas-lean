# Inductive biases and variable creation in self-attention

Edelman, Goel, Kakade and Zhang showed that bounded-norm self-attention heads have capacity scaling only logarithmically with the context length and can represent sparse Boolean functions of the sequence, giving sample complexity logarithmic in the sequence length.

**Theorem (Edelman–Goel–Kakade–Zhang, 2022).** Consider a single self-attention head acting on sequences $X \in \mathbb{R}^{T \times d}$ whose rows (tokens) have Euclidean norm at most $B_X$, with scalar output at a designated position computed through an $L_\sigma$-Lipschitz activation from value and query–key matrices $W_V$, $W_{QK}$ whose spectral and $(2,1)$-norms are bounded by given constants. Then:

1. (Capacity) For every $\varepsilon > 0$ and every $m$ input sequences, the $\ell_\infty$ covering number of this class of heads satisfies $\log\mathcal{N}_\infty(\varepsilon) \le \frac{K}{\varepsilon^2}\log(dmT)$, where $K$ is an explicit polynomial in $L_\sigma$, $B_X$ and the norm bounds, independent of $T$, $d$ and $m$. The bound grows logarithmically, not polynomially, in the context length $T$ and the embedding dimension $d$; similar bounds, with factors exponential in the depth, hold for multi-layer transformers with norm-bounded weights. The resulting generalization bounds scale with $\log T$.
2. (Sparse variable creation) Under the deterministic positional embeddings of the source, for every set of $s$ positions: a transformer with one attention head followed by a feedforward network, with attention weight norms as in the source's construction and feedforward weight norms $O(\mathrm{poly}(s))$, exactly represents every *symmetric* $s$-sparse Boolean function of the input bits (one depending only on the Hamming weight of the $s$ selected bits); and a transformer with $s$ heads followed by a feedforward network, with feedforward weight norms $O(\mathrm{poly}(s)\cdot 2^s)$, exactly represents every $s$-sparse Boolean function on those positions.

Consequently, $s$-sparse Boolean functions of a length-$T$ sequence are learnable by norm-bounded transformers from a number of samples that grows logarithmically in $T$.

## Expansion

The covering bound views the attention head as a composition of the softmax, whose Jacobian is bounded so that errors in the attention scores enter through their $\ell_\infty$ norm over the $T$ tokens rather than their sum, with linear maps whose $(2,1)$-norms are bounded; Zhang's covering bound for linear classes under $(2,1)$-norm constraints, applied to all $mT$ token inputs at once, yields covering numbers with only the factor $\log(dmT)$. For the representation results, a single head with large query–key scores on the $s$ selected positions attends uniformly to them, so its output is the average of their embeddings; this average determines the Hamming weight of the selected bits, which suffices exactly for symmetric functions (it cannot distinguish $(1, 0)$ from $(0, 1)$). For an arbitrary $s$-sparse function, $s$ heads each attend to one selected position, the feedforward network receives all $s$ bits, and computing an arbitrary Boolean function of them with a feedforward network costs norms of order $\mathrm{poly}(s)\cdot 2^s$.

Key unstated prerequisites needed before this node is ready for formalization:

- Self-attention heads with norm-bounded weights and Lipschitz softmax.
- Covering numbers of norm-bounded linear classes and their composition.
- Positional encodings and attention-based selection of sparse positions.

## Depends on

- [Rademacher generalization bound for bounded function classes](../../generalization-bounds-and-concentration/rademacher-and-margin-bounds/rademacher-generalization-bound.md)

## Proof depends on

- [Rademacher generalization bound for bounded function classes](../../generalization-bounds-and-concentration/rademacher-and-margin-bounds/rademacher-generalization-bound.md)

## Sources

- B. L. Edelman, S. Goel, S. Kakade and C. Zhang, "Inductive biases and variable creation in self-attention mechanisms", Proceedings of the 39th International Conference on Machine Learning (ICML 2022), PMLR 162, [proceedings.mlr.press](https://proceedings.mlr.press/v162/edelman22a.html) (Theorem 4.2 and Corollary 4.5 for the covering number of a head with the factor $\log(dmT)$; Theorem 4.7 for multi-layer transformers; Proposition B.1 with Lemma B.2 for the symmetric one-head and the general $s$-head sparse constructions).
