# Log-precision decoding with intermediate tokens

This node concerns the language class $\mathsf{CoT}(t(n))$ of Merrill and
Sabharwal (§§2 and 2.1). A fixed-depth decoder-only transformer reads a word $x$ of
length $n$ over a finite alphabet, feeds back $t(n)$ predictions and gives
a decision. Here $t:\mathbb N\to\mathbb N$ counts intermediate tokens.
The precision budget is at most $c\log(n+t(n))$ bits for a fixed constant
$c$ in the asymptotic regime. The vocabulary contains an accept symbol $1$.

## Expansion

1. Specify the next-token map $f$ in the causal recurrence. Fix the heads,
   dimensions, feedforward width and parameters independently of length.
   Use token embeddings plus position vectors computable in logarithmic
   time, affine queries, keys and values on normalized inputs, and a linear
   classifier read at the last position. Detail the affine pooling and
   residual addition, then the normalized two-affine-map feedforward block
   with a linear-time nonlinearity and its residual addition (Appendix A).
2. Distinguish softmax attention from saturated attention, which averages
   over all maximizing positions. Reconcile the key index in the score
   in Appendix A.3 with the two positions in Definition 2. Specify rounding,
   normalization at constant inputs, and how the classifier selects a token.
   For the simulations in §3 use projected pre-norm before the sublayers,
   accounting for the use of multi-pre-norm via Proposition 1.
3. Reconcile the word-valued extension in §2 with the single-token decision.
   The reading to check against §§3 and 4 is acceptance when
   $f(R_f(t(n),x))=1$, with no feedback at $t(n)=0$. Specify the initial
   prefix for empty input, precision at small lengths and how the end of
   intermediate generation is determined without advice about $n$.

## Depends on

- [Autoregressive extension of a next-token map](autoregressive-extension.md)
- [One step of a causal decoder from its component maps](causal-decoder-recurrence.md)
- [Projected pre-norm](projected-pre-norm.md)
- [Multi-pre-norm](multi-pre-norm.md)
- [Softmax](../../attention-and-low-rank-adaptation/softmax-attention-basics/softmax.md)
- [Transformer layers, numeric regimes and decoding conventions](../../transformers-and-language-models/transformer-layers-numeric-regimes-and-decoding-conventions.md)

## Background

- [Unique-hard and bounded-Lipschitz transformer language recognizers](hard-attention-transformer-language-recognizer.md)
- [Unique-hard-attention transformers lie in non-uniform $\mathsf{AC}^0$](unique-hard-attention-in-ac0.md)
- [Hard-attention transformers cannot compute Parity or 2-Dyck](hard-attention-cannot-compute-parity.md)

## Sources

- W. Merrill and A. Sabharwal, [*The Expressive Power of Transformers with Chain of Thought*](https://proceedings.iclr.cc/paper_files/paper/2024/file/1f59721c106ea80f613299039112f651-Paper-Conference.pdf), ICLR 2024, §§2 and 2.1, pp. 4 and 5; §§3.2 and 3.3, pp. 6 to 8; §4, pp. 8 and 9; Appendix A, pp. 11 to 13, including Proposition 1.
- W. Merrill and A. Sabharwal, [*The Parallelism Tradeoff: Limitations of Log-Precision Transformers*](https://aclanthology.org/2023.tacl-1.31.pdf), TACL 11 (2023), §4.1, Definition 6, p. 536, and Appendix A, pp. 544 and 545 (precision and summation).
