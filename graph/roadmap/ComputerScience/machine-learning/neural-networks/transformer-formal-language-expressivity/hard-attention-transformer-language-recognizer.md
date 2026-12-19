# Unique-hard and bounded-Lipschitz transformer language recognizers

A transformer formal-language recognizer maps nonempty strings over a finite alphabet to binary acceptance using fixed-depth self-attention and position-wise maps; Hahn's hard and soft models and Hao et al.'s GUHAT and UHAT fix this semantics differently.

Let $\Sigma$ be a finite nonempty alphabet and let $d \ge 1$, $L \ge 1$, and $H \ge 1$ be integers denoting the model dimension, depth, and number of attention heads per layer.

The sources use different recognizer models; they are stated separately here and are not interchangeable.

1. **Hahn's models (Hahn, §3, Eqs. (1)–(3)).** Layer $0$ is $y^{(0)}_i = f(v_i, p_i)$, combining the input symbol's embedding $v_i$ with a positional embedding $p_i$ from a sequence $p_1, p_2, \dots$ independent of the input (for example by addition or concatenation). In each layer, each head at position $i$ attends over the **full row** and outputs either the value at the score-maximizing position, with ties going to the first maximizer (**hard attention**), or the softmax average normalized over the full row (**soft attention**). The new activation $y^{(k)}_i$ is a function of $y^{(k-1)}_i$ and the head outputs. Acceptance is read at the final end-marker position.
2. **Hao et al.'s models (Hao, Angluin and Frank, Definitions 7–12, §4).** *GUHAT*: activations from an arbitrary set, with arbitrary attention-score and position-wise functions, and each head selecting the leftmost score maximizer (Definition 8). *UHAT* (Definitions 11–12): activations in $\mathbb{Q}^d$; input $f_e(\sigma) + p(i, n)$; bilinear scores $y^\top A_{k,h}\, y'$; optional future or past masking; ReLU feed-forward maps; and an output computed by a ReLU feed-forward network followed by a softmax at the **last position** (§4.1), accepting iff the value is at least $1/2$.
3. **Masked unique-hard attention (Yang et al., layer definition).** Real vector activations; each head uses no mask, a strict future mask or a strict past mask, with leftmost **or** rightmost selection; residual connections; when the visible set is empty the head outputs the zero vector; and acceptance by a nonnegative linear readout at the last position.

## Depends on

- [Softmax](../../attention-and-low-rank-adaptation/softmax-attention-basics/softmax.md)
- [Single-head scaled dot-product attention](../../attention-and-low-rank-adaptation/softmax-attention-basics/attn.md)

## Proof depends on

- [Softmax](../../attention-and-low-rank-adaptation/softmax-attention-basics/softmax.md)
- [Single-head scaled dot-product attention](../../attention-and-low-rank-adaptation/softmax-attention-basics/attn.md)

## Background

- [Rational attention and averaging over maxima](../../transformers-and-language-models/rational-attention.md): a different tie rule from unique hard attention.
- [Autoregressive decoding by a rational transformer](../../transformers-and-language-models/rational-autoregressive-decoding.md)
- [Single-pass transformers with bounded precision](../../transformers-and-language-models/single-pass-bounded-precision-transformers.md)

## Sources

- M. Hahn, *Theoretical limitations of self-attention in neural sequence models*, Transactions of the Association for Computational Linguistics 8 (2020), 156–171, Section 3. <https://doi.org/10.1162/tacl_a_00306>
- Y. Hao, D. Angluin, and R. Frank, *Formal language recognition by hard attention transformers: perspectives from circuit complexity*, Transactions of the Association for Computational Linguistics 10 (2022), 800–810, Section 4. <https://doi.org/10.1162/tacl_a_00490>
