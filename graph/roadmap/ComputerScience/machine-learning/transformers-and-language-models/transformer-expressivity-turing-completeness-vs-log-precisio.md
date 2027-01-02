# Transformer expressivity: Turing completeness vs log-precision TC0 upper bound

This node collects expressivity results for transformers, each for its own model.

## Expansion

1. **Turing completeness.** Pérez, Barceló, and Marinkovic’s Theorem 6 (not read; unverified) for the encoder–decoder with exact rational arithmetic, hard attention, positional coordinates $i,1/i,1/i^2$ for $i\ge 1$, and no a priori bound on the number of autoregressive steps. The construction uses one encoder layer and three decoder layers.
    - Machine normalization and the input and acceptance conventions, including the empty input.
    - The encoder’s realization of the keys and values for input lookup on nonempty inputs.
    - Correctness of the transition map in Lemma 8 (not read; unverified).
    - Correctness of the final read-symbol selection in Lemma 11 (not read; unverified).
    - Correctness of the simulation at every step and equivalence of acceptance.
2. **Circuit upper bound.** Merrill and Sabharwal’s Theorem 2 (not read; unverified) for single-pass transformers using arithmetic with $O(\log n)$ bits of precision on inputs of length $n$ and feedforward maps computable in linear space.
    - The definitions of logspace uniformity for threshold circuits and of the summation-depth parameter $d_\oplus$.
    - A logspace-uniform threshold-circuit simulation of a depth-$d$ transformer with depth bound $3+(9+2d_\oplus)d$, and containment in $\mathsf{TC}^0$.
    - Limits on which problems these transformers can solve, conditional on an appropriate unproved separation such as $\mathsf{L}\ne\mathsf{P}$.
3. **Model comparison.** Compatibility of the two results under their different assumptions on precision, attention, and decoding. Neither result establishes an unconditional separation.

**Statement prerequisites.** Exact specifications of the encoder–decoder and single-pass models, including their respective precision, attention, and decoding conventions.

## Depends on

- [Transformer layers, numeric regimes and decoding conventions](transformer-layers-numeric-regimes-and-decoding-conventions.md)
- [Deterministic Turing machine with a right-infinite tape](deterministic-single-tape-turing-machine.md)
- [Log-space computable functions](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/log-space-computable.md)
- [Deterministic logarithmic space](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/log-space.md)
- [The complexity class P](../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/p.md)

## Proof depends on

- [Hard attention retrieves the input symbol at a clamped position](hard-attention-input-position-lookup.md)
- [Hard attention computes scaled tape-head positions](hard-attention-averages-head-moves.md)
- [Hard attention retrieves the last write to the next tape cell](hard-attention-last-tape-write.md)

## Sources

- Attention is Turing Complete (Perez, Barcelo, Marinkovic, JMLR 22, 2021), Theorem 6. <https://jmlr.csail.mit.edu/papers/volume22/20-302/20-302.pdf>
- The Parallelism Tradeoff: Limitations of Log-Precision Transformers (Merrill & Sabharwal, TACL 2023; arXiv:2207.00729) — arXiv / TACL: Theorem 2 (uniform simulation by threshold circuits). <https://arxiv.org/abs/2207.00729>
