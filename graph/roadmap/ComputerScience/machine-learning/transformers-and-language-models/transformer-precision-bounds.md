# Precision bounds for transformer operations

For a positive integer $p$, a fixed-arity operation on binary strings has **$p$-precision** in the sense of Merrill and Sabharwal if each argument and the result have at most $p$ bits and a Turing machine computes the operation in space at most $p$. The bound applies to each argument, not to the sum of their lengths.

In a transformer the width restriction covers the values in every layer and the intermediate results of the embedding, attention, activation and arithmetic operations. Summing a variable number of terms is a separate operation: the prescribed approximate sum has a $p$-bit result, not an unrestricted exact result.

A fixed precision budget is independent of the input length $n$. In the **logarithmic** regime the budget is $p=O(\log n)$ for a fixed finite alphabet $\Sigma$. For the position embedding, symbols are encoded by binary integers bounded by $|\Sigma|$ and positions by binary integers from $1$ through $n$. The budget must accommodate these encodings; footnote 11 of the source assumes $\log|\Sigma|+\log n\le p$, for $n\ge 1$ where $\log n$ is defined. The asymptotic bound does not prescribe a zero-bit representation at length one.

## Depends on

- [Space-bounded multi-tape machine](../../../TheoryOfComputation/complexity-classes/time-and-space-classes-on-multi-tape-machines/space-bounded-by.md)

## Proof depends on

None.

## Sources

- W. Merrill and A. Sabharwal, [*The Parallelism Tradeoff: Limitations of Log-Precision Transformers*](https://aclanthology.org/2023.tacl-1.31.pdf), TACL 11 (2023), §4.1, Definition 6 and the discussion of summation, p. 536; §4.5, including footnote 11, p. 537.
- J. Pérez, P. Barceló and J. Marinković, [*Attention is Turing Complete*](https://jmlr.csail.mit.edu/papers/volume22/20-302/20-302.pdf), JMLR 22 (2021), §5, p. 19, for the contrast with fixed precision.
