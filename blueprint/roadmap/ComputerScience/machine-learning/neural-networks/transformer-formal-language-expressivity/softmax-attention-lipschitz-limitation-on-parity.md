# Lipschitz sensitivity limitation of softmax transformers

In a fixed-depth bounded-Lipschitz softmax transformer, flipping any single non-readout input symbol perturbs the readout by $O(1/n)$, forcing next-symbol cross-entropy on Parity to converge to unigram chance as $n \to \infty$.

Consider a fixed-depth ($L \ge 1$) softmax transformer encoder over $\{0, 1\}^n$ with $H \ge 1$ heads per layer, bounded token and positional embeddings, bounded-Lipschitz position-wise feed-forward maps and layer normalizations, and attention logits bounded in magnitude independently of input length $n$. Let $n$ be the readout position.

1. **Single-symbol stability at non-readout positions (Hahn, Lemma 5).** There exists a constant $C > 0$, independent of $n$, such that for any two strings $w, w' \in \{0, 1\}^n$ differing only at a single coordinate $k < n$ (strictly distinct from the readout position $n$, whose own embedding enters directly via the residual stream), the final scalar output $T(w) \in \mathbb{R}$ satisfies

    $$
    \bigl|T(w) - T(w')\bigr| \le \frac{C}{n}.
    $$

2. **Asymptotic cross-entropy limitations (Hahn, Theorem 6).** Under the next-symbol prediction distributions of Hahn (2020, Section 6), as sequence length $n \to \infty$, the expected cross-entropy of any such fixed-parameter bounded-Lipschitz softmax transformer converges to the unigram baseline entropy on $\mathrm{PARITY}$ and remains bounded below by at least a positive constant $\varepsilon > 0$ above the optimal entropy on $\mathrm{Dyck}_2$.

## Depends on

- [Softmax](../../attention-and-low-rank-adaptation/softmax-attention-basics/softmax.md)
- [Single-head scaled dot-product attention](../../attention-and-low-rank-adaptation/softmax-attention-basics/attn.md)
- [Unique-hard and bounded-Lipschitz transformer language recognizers](hard-attention-transformer-language-recognizer.md)

## Proof depends on

- [Softmax](../../attention-and-low-rank-adaptation/softmax-attention-basics/softmax.md)
- [Single-head scaled dot-product attention](../../attention-and-low-rank-adaptation/softmax-attention-basics/attn.md)
- [Unique-hard and bounded-Lipschitz transformer language recognizers](hard-attention-transformer-language-recognizer.md)

## Sources

- M. Hahn, *Theoretical limitations of self-attention in neural sequence models*, Transactions of the Association for Computational Linguistics 8 (2020), 156–171, Lemma 5 and Theorem 6. <https://doi.org/10.1162/tacl_a_00306>
