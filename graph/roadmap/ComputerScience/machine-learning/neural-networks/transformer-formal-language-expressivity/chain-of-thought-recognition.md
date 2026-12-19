# Log-precision decoding with intermediate tokens

This node concerns the language class $\mathsf{CoT}(t(n))$ of Merrill and
Sabharwal (§§2 and 2.1). A fixed-depth decoder-only transformer reads a word $x$ of
length $n$ over a finite alphabet, feeds back $t(n)$ predictions and gives
a decision. Here $t:\mathbb N\to\mathbb N$ counts intermediate tokens.
The precision budget is at most $c\log(n+t(n))$ bits for a fixed constant
$c$ in the asymptotic regime. The vocabulary contains an accept symbol $1$.

For both directions of the simulation, this page imposes the following
uniformity convention, not an assertion that §2 specifies such a clock.
Put $N=n+t(n)+2$. One fixed deterministic multi-tape machine on unary
$n$ must output the exact count $t(n)$ and a positive even precision
$p(n)\le c\log_2 N$ in binary, within $O(N\log^a N)$ time for some
fixed $a\ge 0$ and $O(\log N)$ work space. The precision stays fixed
throughout the run. Neither quantity is supplied as advice.

Use a reserved beginning marker followed by $x$, with $n=|x|$ excluding
that marker. For the next-token map $f$ at this precision and marked word
$u$, this page tests $f(R_f(t(n),u))=1$. The answer is not fed back:
zero intermediate steps give the first prediction, and the empty word
still supplies the marker. All component maps, including parameter
representation, rounding and classifier ties, must be uniform in $p$.
For these simulation targets require deterministic algorithms using
$O(\log N)$ space and $O(\log^b N)$ time per fixed-arity primitive for a
fixed $b\ge 1$. For a row of $r>0$ terms require a sequential-tape
algorithm taking $O(r\log^b N)$ time and a log-space evaluation with
read-only access to the terms. These are separate resource requirements,
not consequences of the bit width.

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
   Use projected pre-norm for the lower bounds in §3.
3. Compare the marked-input decision convention above with the word-valued
   extension of §2 and the output steps of §§3 and 4. Distinguish an exact
   count computed by the clock from an upper bound on the length of a run.

## Depends on

- [Autoregressive extension of a next-token map](autoregressive-extension.md)
- [One step of a causal decoder from its component maps](causal-decoder-recurrence.md)
- [Projected pre-norm](projected-pre-norm.md)
- [Multi-pre-norm](multi-pre-norm.md)
- [Softmax](../../attention-and-low-rank-adaptation/softmax-attention-basics/softmax.md)
- [Transformer layers, numeric regimes and decoding conventions](../../transformers-and-language-models/transformer-layers-numeric-regimes-and-decoding-conventions.md)
- [Time-bounded multi-tape machine](../../../../TheoryOfComputation/complexity-classes/machine-models-and-simulation-overheads/time-and-space-classes-on-multi-tape-machines/time-bounded-by.md)
- [Space-bounded multi-tape machine](../../../../TheoryOfComputation/complexity-classes/machine-models-and-simulation-overheads/time-and-space-classes-on-multi-tape-machines/space-bounded-by.md)

## Background

- [Strict attention mask](../transformer-recognizers/masked-hard-attention-transformers/strict-mask.md)
- [Unmasked positions](../transformer-recognizers/masked-hard-attention-transformers/visible-2.md)
- [Unique-hard-attention transformers lie in non-uniform $\mathsf{AC}^0$](unique-hard-attention-in-ac0.md)
- [Hard-attention transformers cannot compute Parity or 2-Dyck](hard-attention-cannot-compute-parity.md)

## Sources

- W. Merrill and A. Sabharwal, [*The Expressive Power of Transformers with Chain of Thought*](https://proceedings.iclr.cc/paper_files/paper/2024/file/1f59721c106ea80f613299039112f651-Paper-Conference.pdf), ICLR 2024, §§2 and 2.1, pp. 4 and 5; §§3.2 and 3.3, pp. 6 to 8; §4, pp. 8 and 9; Appendix A, pp. 11 to 13, including Proposition 1.
- W. Merrill and A. Sabharwal, [*The Parallelism Tradeoff: Limitations of Log-Precision Transformers*](https://aclanthology.org/2023.tacl-1.31.pdf), TACL 11 (2023), §4.1, Definition 6, p. 536, and Appendix A, pp. 544 and 545 (precision and summation).
