# Transformer formal-language and circuit expressivity

Formal-language and circuit-complexity characterizations of fixed-depth transformer encoders and autoregressive decoders: unique-hard-attention formal-language recognizers, Hahn's hard-attention and softmax limitations on Parity, membership in non-uniform $\mathsf{AC}^0$, characterization of masked hard attention by $\mathsf{FO}[<]$, and serial expressivity with chain of thought.

- [Hard-attention transformers cannot compute Parity or 2-Dyck](hard-attention-cannot-compute-parity.md)
- [Lipschitz sensitivity limitation of softmax transformers](softmax-attention-lipschitz-limitation-on-parity.md)
- [Unique-hard-attention transformers lie in non-uniform $\mathsf{AC}^0$](unique-hard-attention-in-ac0.md)
- [Masked unique-hard-attention transformers characterize $\mathsf{FO}\[<\]$](unique-hard-attention-and-first-order-logic.md)

## Chain-of-thought decoding

- [Autoregressive extension of a next-token map](autoregressive-extension.md)
- [Layer normalization to a centered unit vector](centered-unit-layer-norm.md)
- [Projected pre-norm](projected-pre-norm.md)
- [Multi-pre-norm](multi-pre-norm.md)
- [One step of a causal decoder from its component maps](causal-decoder-recurrence.md)
- [Log-precision decoding with intermediate tokens](chain-of-thought-recognition.md)
- [Simulating multi-pre-norm with projected pre-norm](multi-pre-norm-simulation.md)
- [Space bound for chain-of-thought recognition](chain-of-thought-space-bound.md)
- [Time bound for chain-of-thought recognition](chain-of-thought-time-bound.md)
- [Layer-norm hash of two real numbers](layer-norm-hash.md)
- [Positive rescaling in a layer-norm hash](layer-norm-hash-scaling.md)
- [Equality test by the inner product of layer-norm hashes](layer-norm-hash-equality.md)
- [Regular language recognition with linear intermediate generation](chain-of-thought-regular-languages.md)
- [Simulation of polynomially bounded multi-tape runs by a decoder](chain-of-thought-machine-simulation.md)
- [Polynomial intermediate generation and polynomial time](chain-of-thought-polynomial-time.md)
- [Boolean RASP programs on finite words](boolean-rasp-program.md)
- [Strict linear temporal logic on finite words](strict-finite-word-temporal-logic.md)

## Related topics

- [Single-head scaled dot-product attention](../../attention-and-low-rank-adaptation/softmax-attention-basics/attn.md): single-head scaled dot-product attention
- [Transformer expressivity: Turing completeness vs log-precision TC0 upper bound](../../transformers-and-language-models/transformer-expressivity-turing-completeness-vs-log-precisio.md): Turing completeness vs log-precision TC0 umbrella node
