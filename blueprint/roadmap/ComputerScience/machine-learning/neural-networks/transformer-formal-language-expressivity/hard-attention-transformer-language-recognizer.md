# Unique-hard and bounded-Lipschitz transformer language recognizers

A transformer formal-language recognizer maps nonempty strings over a finite alphabet to binary acceptance using fixed-depth unique-hard or bounded-Lipschitz softmax self-attention and position-wise maps.

Let $\Sigma$ be a finite nonempty alphabet and let $d \ge 1$, $L \ge 1$, and $H \ge 1$ be integers denoting the model dimension, depth, and number of attention heads per layer.

A **formal-language transformer encoder recognizer** over $\Sigma$ specifies:

1. a token embedding $e : \Sigma \to \mathbb{R}^d$ and positional encodings $p_{n, i} \in \mathbb{R}^d$ for input length $n \ge 1$ and position $i \in \{1, \dots, n\}$, forming initial vectors $x^{(0)}_i = e(w_i) + p_{n, i}$;
2. for each layer $\ell \in \{1, \dots, L\}$ and head $h \in \{1, \dots, H\}$, pairwise attention scores $s_{\ell, h}(u, v) = d_k^{-1/2} \langle Q u, K v \rangle$ (with per-head projections $Q, K, V$ and key dimension $d_k \ge 1$) evaluated over visible key sets $M_i \subseteq \{1, \dots, n\}$ ($M_i \ne \emptyset$), combined either by:
   - **unique-hard attention (UHAT)**: weight $1$ on the unique position $j^* \in M_i$ maximizing $s_{\ell, h}(u_i, u_j)$ under a fixed tie-breaking order (leftmost or rightmost) for $u_k = x^{(\ell-1)}_k$; or
   - **bounded-Lipschitz softmax attention**: row-normalized weights $\alpha_{ij} = \operatorname{softmax}_{j \in M_i}(s(u_i, u_j))$ with uniformly bounded logits and Lipschitz layer maps;
3. residual updates and position-wise maps $F_\ell : \mathbb{R}^d \to \mathbb{R}^d$ producing $x^{(\ell)}_i$;
4. an acceptance readout $r : \mathbb{R}^d \to \{0, 1\}$ evaluated at a designated readout position (such as position $n$), defining the recognized language $\mathcal{L} \subseteq \Sigma^+$.

Unlike general architectural specifications of numeric precision and autoregressive decoding, this recognizer model fixes the formal-language acceptance semantics used in circuit-complexity lower and upper bounds.

## Depends on

- [Softmax](../../attention-and-low-rank-adaptation/softmax-attention-basics/softmax.md)
- [Single-head scaled dot-product attention](../../attention-and-low-rank-adaptation/softmax-attention-basics/attn.md)

## Proof depends on

- [Softmax](../../attention-and-low-rank-adaptation/softmax-attention-basics/softmax.md)
- [Single-head scaled dot-product attention](../../attention-and-low-rank-adaptation/softmax-attention-basics/attn.md)

## Background

- [Transformer layers, numeric regimes and decoding conventions](../../transformers-and-language-models/transformer-layers-numeric-regimes-and-decoding-conventions.md): general transformer architecture, numeric precision, and autoregressive decoding conventions (this page specializes to formal-language encoder recognizers)

## Sources

- M. Hahn, *Theoretical limitations of self-attention in neural sequence models*, Transactions of the Association for Computational Linguistics 8 (2020), 156–171, Section 2. <https://doi.org/10.1162/tacl_a_00306>
- Y. Hao, D. Angluin, and R. Frank, *Formal language recognition by hard attention transformers: perspectives from circuit complexity*, Transactions of the Association for Computational Linguistics 10 (2022), 800–810, Section 2. <https://doi.org/10.1162/tacl_a_00490>
