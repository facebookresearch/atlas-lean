# First maximum index on a common CRCW PRAM

Let $x_1,\ldots,x_n$ be an array of $n \ge 1$ elements of a totally ordered set, with a single cell per element and constant-time comparisons. Initialise shared flags $b_1,\ldots,b_n$ to zero. Process all $n^2$ ordered pairs $(i,j)$ in parallel. The operation for $(i,j)$ writes $1$ to $b_i$ if the following condition holds and makes no write otherwise:

$$
x_i < x_j \quad\text{or}\quad (x_i=x_j \text{ and } j<i).
$$

The common CRCW computation leaves exactly one flag at zero. Its index is the least index attaining the maximum. This identifies the index in $O(1)$ parallel time with $O(n^2)$ operations.

## Depends on

- [Parallel time on a common CRCW PRAM](common-crcw-parallel-time.md)
- [CRCW-Common legality of a PRAM step](../pram-steps-memory-access-legality-and-pointer-ju/common-legal.md)

## Proof depends on

- [A Common-legal step stores each writer's value](../pram-steps-memory-access-legality-and-pointer-ju/step-crcw-of-common.md)
- [Unwritten cells are unchanged by a PRAM step](../pram-steps-memory-access-legality-and-pointer-ju/step-crcw-of-no-writer.md)

## Sources

- U. Vishkin, [*Thinking in Parallel: Some Basic Data-Parallel Algorithms and Techniques*](https://users.umiacs.umd.edu/~vishkin/PUBLICATIONS/classnotes.pdf), University of Maryland, 12 October 2010, §§2.1–2.2, pp. 8–9 and 12–13, for the common write rule and work and time conventions; §8, p. 52, for the input; §8.1, pp. 53–54, for the constant-time work-depth algorithm, specifically the prose immediately before the loops on p. 54 for the tie rule and unique zero.
