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

1. Specify the binary input and decision encoding, the step counter and
   the time to determine when the decoder should answer.
2. Justify the cost per pair in the scan of stored keys and values for
   every permitted operation, including the chosen precision and sum.
   Relate the factors in $\log(n+t(n))$ in §4 to the logarithms of $n$
   in §1.1, stating the growth assumptions on $t$ that this needs.

## Depends on

- [Log-precision decoding with intermediate tokens](chain-of-thought-recognition.md)
- [Deterministic time classes on multi-tape machines](../../../../TheoryOfComputation/complexity-classes/time-and-space-classes-on-multi-tape-machines/dtime.md)
- [Time-bounded multi-tape machine](../../../../TheoryOfComputation/complexity-classes/time-and-space-classes-on-multi-tape-machines/time-bounded-by.md)

## Sources

- W. Merrill and A. Sabharwal, [*The Expressive Power of Transformers with Chain of Thought*](https://proceedings.iclr.cc/paper_files/paper/2024/file/1f59721c106ea80f613299039112f651-Paper-Conference.pdf), ICLR 2024, §1.1, pp. 2 and 3, and §4, Theorem 3 and proof, pp. 8 and 9.
- W. Merrill and A. Sabharwal, [*The Parallelism Tradeoff: Limitations of Log-Precision Transformers*](https://aclanthology.org/2023.tacl-1.31.pdf), TACL 11 (2023), Appendix A, Definitions 13 to 15, p. 544 (iterated summation).
