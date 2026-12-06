# Unique-hard and bounded-Lipschitz transformer language recognizers

A transformer formal-language recognizer maps nonempty strings over a finite alphabet to binary acceptance using fixed-depth self-attention and position-wise maps; Hahn's hard and soft models and Hao et al.'s GUHAT and UHAT fix this semantics differently.

Let $\Sigma$ be a finite nonempty alphabet and let $d \ge 1$, $L \ge 1$, and $H \ge 1$ be integers denoting the model dimension, depth, and number of attention heads per layer.

The sources use different recognizer models; they are stated separately here and are not interchangeable.

1. **Hahn's models (Hahn, §3).** Initial vectors $x^{(0)}_i = e(w_i) + p_{n,i}$ from a token embedding and positional encodings, for $i = 1, \dots, n$, where the input ends with an end marker. In layer $\ell$, head $h$ at position $i$ attends over the **full row** $\{1, \dots, n\}$ with scores $s_{\ell,h}(x^{(\ell-1)}_i, x^{(\ell-1)}_j)$ and outputs either the value of the score-maximizing position, ties going to the first maximizer (**hard attention**), or the softmax average $\sum_j \alpha_{ij} v_j$ normalized over the full row (**soft attention**). The new activation $x^{(\ell)}_i$ is a function of $x^{(\ell-1)}_i$ and the head outputs. Acceptance is read from the activation **at the final end-marker position**.
2. **Hao et al.'s models (Hao, Angluin and Frank, §§4.2–4.3).** *GUHAT* (generalized unique-hard attention): activations are arbitrary vectors, attention scores and position-wise maps are arbitrary functions, and each head selects the unique score maximizer (leftmost on ties). *UHAT*: the restriction to rational-valued activations, with position-wise maps given by ReLU feed-forward networks. Acceptance is read at a designated position.
3. **Masked unique-hard attention (Yang et al.).** As in UHAT, but head $h$ at position $i$ attends only over a visible set $M_i$ given by a mask (for instance strict future masking, keys $j < i$); when $M_i$ is empty the head outputs the zero vector.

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
