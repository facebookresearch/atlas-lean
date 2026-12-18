# Space bound for chain-of-thought recognition

Theorem 4 concerns the deterministic work space needed to decide a language
by log-precision decoding. Its target is

$$
\mathsf{CoT}(t(n))\subseteq\mathsf{SPACE}(t(n)+\log n),
$$

where $n$ is input length, $t(n)$ counts intermediate tokens and
$\mathsf{SPACE}(s)$ allows $O(s(n))$ work space on a deterministic
multi-tape machine. The logarithmic case in §1.1 is containment in
$\mathsf L$ for $t(n)=O(\log n)$; no converse is claimed. The bound is not
restricted to the strict causal, saturated, projected pre-norm construction.

## Expansion

1. State the replay loop of the proof of Theorem 4 for a given number $k$
   of intermediate tokens: a buffer of the $k$ generated tokens, one
   next-token call at a time on the prefix of length $n+k$, its work space
   cleared after each call. Verify the uniform simulation of one
   next-token call on the growing prefix, including the mask, the value maps and the precision used by
   that call. Check the space bound on each primitive from the 2023
   paper's Definition 6, not just the bit width of its output. Match the
   decoder to the logspace-uniform threshold-circuit simulation cited in §4.
2. Account for stopping in the same space as the replay buffer. Match the
   finite vocabulary, input encoding and final decision to binary language
   recognition. Separate the general bound from its logarithmic case.

## Depends on

- [Log-precision decoding with intermediate tokens](chain-of-thought-recognition.md)
- [Deterministic space classes on multi-tape machines](../../../../TheoryOfComputation/complexity-classes/time-and-space-classes-on-multi-tape-machines/dspace.md)
- [Deterministic logarithmic space](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/log-space.md)

## Proof depends on

- [Transformer expressivity: Turing completeness vs log-precision TC0 upper bound](../../transformers-and-language-models/transformer-expressivity-turing-completeness-vs-log-precisio.md)

## Sources

- W. Merrill and A. Sabharwal, [*The Expressive Power of Transformers with Chain of Thought*](https://proceedings.iclr.cc/paper_files/paper/2024/file/1f59721c106ea80f613299039112f651-Paper-Conference.pdf), ICLR 2024, §1.1, pp. 2 and 3, and §4, Theorem 4 and proof, p. 9.
- W. Merrill and A. Sabharwal, [*The Parallelism Tradeoff: Limitations of Log-Precision Transformers*](https://aclanthology.org/2023.tacl-1.31.pdf), TACL 11 (2023), §§4.1 to 4.5, pp. 536 and 537, and Theorem 2, p. 539 (single-pass circuit simulation).
