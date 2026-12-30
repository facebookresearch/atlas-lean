# Lipschitz sensitivity limitation of softmax transformers

In a fixed-depth bounded-Lipschitz softmax transformer with full-row attention, flipping a single input symbol perturbs the last activation vector by $O(1/n)$; Hahn derives that such transformers cannot predict Parity asymptotically better than unigram chance.

Consider a fixed-depth ($L \ge 1$) softmax transformer encoder over $\{0, 1\}^n$ with $H \ge 1$ heads per layer, bounded token and positional embeddings, bounded-Lipschitz position-wise feed-forward maps and layer normalizations, and attention logits bounded in magnitude independently of input length $n$. Attention is softmax over the full row (Hahn's model), and $y^{(L)}_n(w) \in \mathbb{R}^d$ denotes the last-layer activation vector at the final position $n$.

1. **Single-symbol stability of the last activation (Hahn, Lemma 5).** There exists a constant $C > 0$, independent of $n$, such that for any two strings $w, w' \in \{0, 1\}^n$ differing only at a single coordinate $k < n$ (distinct from the final position $n$, whose own embedding enters directly via the residual stream),

    $$
    \bigl\|y^{(L)}_n(w) - y^{(L)}_n(w')\bigr\| \le \frac{C}{n}.
    $$

    A scalar output $T(w) = r(y^{(L)}_n(w))$ inherits the bound $|T(w) - T(w')| \le \mathrm{Lip}(r)\, C / n$ when the output map $r$ is Lipschitz.

2. **Asymptotic cross-entropy limitations (Hahn, Theorem 6).** Under the next-symbol prediction distributions of Hahn (2020, Section 6), as $n \to \infty$ such transformers cannot predict $\mathrm{PARITY}$ better than the unigram baseline, and that on $\mathrm{Dyck}_2$ their cross-entropy stays at least a positive constant above the optimal entropy. This is a limitation on attainable prediction, not equality for every parameter setting.

## Remarks

- Hahn, Theorem 6, as printed: "As $n \to \infty$, cross-entropy on predicting the next symbol converges to unigram chance level (Parity), or is at least separated from the optimal cross-entropy by some constant $\epsilon > 0$ (2Dyck)." It is printed as a convergence statement.

## Depends on

- [Softmax](../../attention-and-low-rank-adaptation/softmax-attention-basics/softmax.md)
- [Single-head scaled dot-product attention](../../attention-and-low-rank-adaptation/softmax-attention-basics/attn.md)
- [Hahn's transformer](../transformer-recognizers/hahn-transformers/hahn-transformer.md)
- [Hahn's attention modes](../transformer-recognizers/hahn-transformers/hahn-attention.md)
- [Activations of Hahn's transformer](../transformer-recognizers/hahn-transformers/activations.md)

## Proof depends on

- [Softmax](../../attention-and-low-rank-adaptation/softmax-attention-basics/softmax.md)
- [Single-head scaled dot-product attention](../../attention-and-low-rank-adaptation/softmax-attention-basics/attn.md)
- [Attention weights of Hahn's models](../transformer-recognizers/hahn-transformers/weights.md)

## Sources

- M. Hahn, *Theoretical limitations of self-attention in neural sequence models*, Transactions of the Association for Computational Linguistics 8 (2020), 156–171, Lemma 5 and Theorem 6. <https://doi.org/10.1162/tacl_a_00306>
