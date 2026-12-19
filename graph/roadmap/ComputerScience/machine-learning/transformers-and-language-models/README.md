# Transformers and language models

Transformer encoder and decoder models with explicit numeric regimes, their expressivity, and the calibration-based lower bound on hallucination for generative language models.

- [Calibration of predictors and the calibrated-LM hallucination lower bound](calibration-of-predictors-and-the-calibrated-lm-hallucinatio.md)
- [Transformer expressivity: Turing completeness vs log-precision TC0 upper bound](transformer-expressivity-turing-completeness-vs-log-precisio.md)
- [Multi-head self-attention over real vectors](multi-head-self-attention.md)
- [Rational attention and averaging over maxima](rational-attention.md)
- [Rational transformer encoder and decoder layers](rational-transformer-layers.md)
- [Autoregressive decoding by a rational transformer](rational-autoregressive-decoding.md)
- [Proportion invariance of transformer outputs without positional encodings](transformer-proportion-invariance.md)
- [Precision bounds for transformer operations](transformer-precision-bounds.md)
- [Single-pass transformers with bounded precision](single-pass-bounded-precision-transformers.md)
- [Consistency, best string, equivalence and minimization of RNN language models are undecidable](undecidable-problems-for-rnn-language-models.md)
- [Emptiness of two-layer transformers without positional encodings is undecidable](emptiness-of-two-layer-nope-transformers.md)
- [Satisfiability of transformer encoders with hardmax attention is undecidable](satisfiability-of-hardmax-transformer-encoders.md)
- [Mechanistic interpretability](mechanistic-interpretability/README.md)

## Layer and output conventions

In the real-valued encoder of Vaswani et al., positional vectors are added to token embeddings before the stack. Each layer applies multi-head self-attention and then the same feedforward map at each position. The map consists of an affine transformation, a [Rectified linear unit](../neural-networks/iterated-tent-map-as-a-feedforward-relu-network/relu.md) applied coordinatewise and a second affine transformation. Each sublayer adds its input to its output before layer normalization.

The [Unique hard attention function](../../not-yet-classified/transformer-recognizers/unique-hard-pool.md) picks the first maximizer. This differs from the uniform tie rule in rational hard attention. The [Single-head scaled dot-product attention](../attention-and-low-rank-adaptation/softmax-attention-basics/attn.md) page gives the softmax rule. The output convention also matters: a single encoder pass and repeated calls to a decoder with its previous outputs are distinct computations.

## Sources

- A. Vaswani et al., [*Attention Is All You Need*](https://proceedings.neurips.cc/paper_files/paper/2017/file/3f5ee243547dee91fbd053c1c4a845aa-Paper.pdf), Advances in Neural Information Processing Systems 30 (2017), §§3.1–3.5, pp. 2–6, for the encoder stack.
- Y. Hao, D. Angluin and R. Frank, [*Formal Language Recognition by Hard Attention Transformers: Perspectives from Circuit Complexity*](https://aclanthology.org/2022.tacl-1.46.pdf), TACL 10 (2022), Definitions 8–9, p. 803, for the two tie rules.
- J. Pérez, P. Barceló and J. Marinković, [*Attention is Turing Complete*](https://jmlr.csail.mit.edu/papers/volume22/20-302/20-302.pdf), JMLR 22 (2021), §3, pp. 5–7, for hard attention and autoregressive output.
- W. Merrill and A. Sabharwal, [*The Parallelism Tradeoff: Limitations of Log-Precision Transformers*](https://aclanthology.org/2023.tacl-1.31.pdf), TACL 11 (2023), §4.5, p. 537, for single-pass output.
