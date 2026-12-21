# Constant-time maximum on a common CRCW PRAM

Let $x_1,\ldots,x_n$ be an array of $n \ge 1$ elements of a totally ordered set, with a single cell per element and constant-time comparisons. A common CRCW PRAM with $n^2$ processors can return $\max_{1\le i\le n}x_i$ in $O(1)$ parallel time.

Start with a zero flag for each position. For all ordered pairs $(i,j)$ in parallel, processor $(i,j)$ writes $1$ to flag $i$ if $x_i < x_j$ and makes no write otherwise. Then, in parallel, each position $i$ whose flag is still zero contributes a write of $x_i$ to the same output cell. These writes agree even when several positions attain the maximum.

## Depends on

- [Parallel time on a common CRCW PRAM](common-crcw-parallel-time.md)
- [CRCW-Common legality of a PRAM step](../pram-steps-memory-access-legality-and-pointer-ju/common-legal.md)

## Proof depends on

- [A Common-legal step stores each writer's value](../pram-steps-memory-access-legality-and-pointer-ju/step-crcw-of-common.md)
- [Unwritten cells are unchanged by a PRAM step](../pram-steps-memory-access-legality-and-pointer-ju/step-crcw-of-no-writer.md)

## Sources

- D. R. Karger, [*6.854 Advanced Algorithms: Parallel Algorithms*](https://courses.csail.mit.edu/6.854/20/Notes/n32-parallel.html), MIT, Fall 2020 notes, PRAM, differences in practice, for the all-pairs algorithm, the output writes and the processor and time bounds.
- U. Vishkin, [*Thinking in Parallel: Some Basic Data-Parallel Algorithms and Techniques*](https://users.umiacs.umd.edu/~vishkin/PUBLICATIONS/classnotes.pdf), University of Maryland, 12 October 2010, §2.1, pp. 8–9, and §§8–8.1, pp. 52–54, for the common write rule, ordered input, comparison cost and zero flags.
- Background: J. JáJá, *An Introduction to Parallel Algorithms*, Addison-Wesley, 1992 (not read; unverified).
