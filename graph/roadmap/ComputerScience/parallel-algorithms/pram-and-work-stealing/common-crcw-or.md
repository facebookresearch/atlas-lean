# Constant-time OR on a common CRCW PRAM

Let $n \ge 1$ and let $b_0,\ldots,b_{n-1}$ be bits, one per shared memory cell. On a common CRCW PRAM, $n$ processors compute their OR in $O(1)$ parallel time.

Start a separate output cell at $0$. In parallel, processor $i$ reads $b_i$ and writes $1$ to the output cell if $b_i=1$, making no write otherwise. The final bit is $1$ if and only if some input bit is $1$.

## Depends on

- [Parallel time on a common CRCW PRAM](common-crcw-parallel-time.md)
- [CRCW-Common legality of a PRAM step](../pram-steps-memory-access-legality-and-pointer-ju/common-legal.md)

## Proof depends on

- [A Common-legal step stores each writer's value](../pram-steps-memory-access-legality-and-pointer-ju/step-crcw-of-common.md)
- [Unwritten cells are unchanged by a PRAM step](../pram-steps-memory-access-legality-and-pointer-ju/step-crcw-of-no-writer.md)

## Sources

- N. Immerman, [*Descriptive Complexity*, Chapter 5, Parallelism](https://www.cs.umass.edu/~immerman/book/ch5.pdf), author's chapter PDF, pp. 89, 91 and 93: the existential query on a unary relation, the common write rule and the bit layout. Here $b_i$ is the truth bit of the relation at $i$. Springer edition, 1999 (not read; unverified).
- D. R. Karger, [*6.854 Advanced Algorithms: Parallel Algorithms*](https://courses.csail.mit.edu/6.854/20/Notes/n32-parallel.html), MIT, Fall 2020 notes, PRAM, differences in practice, for the constant-time CRCW bound.
- Background: J. JáJá, *An Introduction to Parallel Algorithms*, Addison-Wesley, 1992 (not read; unverified).
