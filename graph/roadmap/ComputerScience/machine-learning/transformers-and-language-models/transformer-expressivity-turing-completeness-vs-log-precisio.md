# Transformer expressivity: Turing completeness vs log-precision TC0 upper bound

This node collects expressivity results for transformers, each for its own model.

## Expansion

1. **Turing completeness.** State and justify Pérez, Barceló, and Marinkovic’s Theorem 6 for the encoder–decoder with exact rational arithmetic, hard attention, positional coordinates $i,1/i,1/i^2$ for $i\ge 1$, and no a priori bound on the number of autoregressive steps. The construction uses one encoder layer and three decoder layers. The linked lemmas cover input lookup, scaled head positions, and last-write retrieval. The machine normalization, the encoder construction that supplies the lookup keys and values, the transition map (Lemma 8), the final read-symbol selection (Lemma 11), and the simulation induction and acceptance equivalence remain to be justified. Specify the input and acceptance conventions, including the empty input.
2. **Circuit upper bound.** State and justify Merrill and Sabharwal’s single-pass result for arithmetic with $O(\log n)$ bits of precision on inputs of length $n$ and feedforward maps computable in linear space. Account for logspace uniformity, containment in $\mathsf{TC}^0$, and the depth bound $3+(9+2d_\oplus)d$ for a depth-$d$ transformer, specifying the source’s summation-depth parameter $d_\oplus$. State any resulting inability to solve particular problems only under the appropriate unproved separation, such as $\mathsf{L}\ne\mathsf{P}$.
3. **Model comparison.** Explain why the different assumptions on precision, attention, and decoding make these results compatible. Neither result establishes an unconditional separation.

**Statement prerequisites.** The deterministic one-tape Turing-machine definition is linked. The existing transformer-model overview is linked for context; exact statement-level specifications of the encoder–decoder and single-pass models, including their respective precision, attention, and decoding conventions, remain necessary.

## Depends on

- [Transformer layers, numeric regimes and decoding conventions](transformer-layers-numeric-regimes-and-decoding-conventions.md)
- [Deterministic Turing machine with a right-infinite tape](deterministic-single-tape-turing-machine.md)

## Proof depends on

- [Hard attention retrieves the input symbol at a clamped position](hard-attention-input-position-lookup.md)
- [Hard attention computes scaled tape-head positions](hard-attention-averages-head-moves.md)
- [Hard attention retrieves the last write to the next tape cell](hard-attention-last-tape-write.md)

## Sources

- Attention is Turing Complete (Perez, Barcelo, Marinkovic, JMLR 22, 2021), Theorem 6. <https://jmlr.csail.mit.edu/papers/volume22/20-302/20-302.pdf>
- The Parallelism Tradeoff: Limitations of Log-Precision Transformers (Merrill & Sabharwal, TACL 2023; arXiv:2207.00729) — arXiv / TACL: Theorem 2 (uniform simulation by threshold circuits). <https://arxiv.org/abs/2207.00729>
