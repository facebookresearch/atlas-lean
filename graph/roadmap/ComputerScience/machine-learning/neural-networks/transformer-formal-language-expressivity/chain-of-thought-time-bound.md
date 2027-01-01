# Time bound for chain-of-thought recognition

The target of Theorem 3 for a log-precision decoder with $t(n)$ intermediate
tokens on inputs of length $n$ is

$$
\mathsf{CoT}(t(n))\subseteq\widetilde{\mathsf{TIME}}(n^2+t(n)^2).
$$

Here $\widetilde{\mathsf{TIME}}(g)$ allows time $O(g(n)\log^a n)$ for some
fixed $a\ge 0$ on a deterministic multi-tape machine without random access.
The upper bound does not require the architectural restrictions of the
lower bounds (§1.1).

## Expansion

1. Use the recognition clock and its fixed precision $p(n)$, with
   $N=n+t(n)+2$. Charge its $O(N\log^a N)$ time for a fixed exponent
   $a\ge 0$ from the clock specification, including count and precision
   computation. Retain the same precision for cached keys
   and values at all prefix lengths.
2. Require uniform $O(\log^b N)$ time per fixed-arity operation for some
   constant $b$, including parameter generation, embeddings, score and
   value maps, comparisons, products, division, exponentiation where used,
   normalization, activation and classification. Verify these costs for
   the chosen arithmetic, including rounding and exceptional cases.
3. For a row of length $r>0$, establish $O(r\log^b N)$ time on sequential
   tapes, including the maximum and tie count for saturated attention or
   the normalization sum for ordinary attention. Account for each iterated
   sum of weighted values with a single final truncation (TACL 2023,
   Definition 15), not a rounded running sum. Handle empty rows separately.
   For polynomial budgets verify the total with the $\log n$ factors
   of §1.1. For faster growth keep track of $\log N$ explicitly unless
   a bound by a fixed power of $\log n$ is established.

## Depends on

- [Log-precision decoding with intermediate tokens](chain-of-thought-recognition.md)
- [One step of a causal decoder from its component maps](causal-decoder-recurrence.md)
- [Deterministic time classes on multi-tape machines](../../../../TheoryOfComputation/complexity-classes/machine-models-and-simulation-overheads/time-and-space-classes-on-multi-tape-machines/dtime.md)
- [Time-bounded multi-tape machine](../../../../TheoryOfComputation/complexity-classes/machine-models-and-simulation-overheads/time-and-space-classes-on-multi-tape-machines/time-bounded-by.md)

## Sources

- W. Merrill and A. Sabharwal, [*The Expressive Power of Transformers with Chain of Thought*](https://proceedings.iclr.cc/paper_files/paper/2024/file/1f59721c106ea80f613299039112f651-Paper-Conference.pdf), ICLR 2024, §1.1, pp. 2 and 3, and §4, Theorem 3 and proof, pp. 8 and 9.
- W. Merrill and A. Sabharwal, [*The Parallelism Tradeoff: Limitations of Log-Precision Transformers*](https://aclanthology.org/2023.tacl-1.31.pdf), TACL 11 (2023), Appendix A, Definitions 13 to 15, p. 544 (iterated summation).
