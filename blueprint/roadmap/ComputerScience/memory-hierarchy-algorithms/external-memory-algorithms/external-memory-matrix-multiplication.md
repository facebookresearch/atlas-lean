# Blocked external-memory matrix multiplication

Partitioning two $n \times n$ matrices into $s \times s$ submatrix blocks with $s = \lfloor \sqrt{M/3} \rfloor$ computes their classical product in $O(n^2/B + n^3/(B\sqrt{M}))$ I/Os in the external-memory model, matching the Hong–Kung lower bound.

Consider the single-disk [external-memory model](the-external-memory-model.md) with internal memory capacity $M$ words and block size $B$ words satisfying $M \ge 3B^2$ (for row-major layout) or $M \ge 3B$ (for block-major layout), and let $A, B'$ be $n \times n$ matrices ($n \ge 1$).

**Theorem (Blocked Matrix Multiplication I/O Upper Bound — Vitter, Section 6, Theorem 6.1).** Choosing tile dimension $s = \lfloor \sqrt{M / 3} \rfloor \ge 1$ so that three $s \times s$ submatrices fit simultaneously in internal memory ($3s^2 \le M$), the standard three-loop blocked multiplication computes $C = A B'$ using

$$
O\!\left(\frac{n^2}{B} + \frac{n^3}{B\sqrt{M}}\right)
$$

I/Os. When $n \ge \sqrt{M}$, the $O(n^3 / (B\sqrt{M}))$ term dominates and is asymptotically optimal for classical $O(n^3)$-product algorithms.

## Proof sketch

Partition $A$, $B'$, and $C$ into $k \times k$ grids of $s \times s$ tiles where $k = \lceil n / s \rceil$. For each output tile $C_{IJ}$ ($1 \le I, J \le k$), load $C_{IJ}$ once into internal memory, loop over $K = 1, \dots, k$ loading tiles $A_{IK}$ and $B'_{KJ}$ into the remaining two-thirds of internal memory, accumulate $C_{IJ} \mathrel{+}= A_{IK} B'_{KJ}$ with zero additional I/Os, and write $C_{IJ}$ back once. Each tile transfer requires $O(s^2 / B + 1)$ I/Os in block-major layout (or $O(s^2 / B + s) = O(s^2 / B)$ in row-major layout when $s \ge B$, i.e., $M \ge 3B^2$). Across all $k^3$ tile multiplications and $k^2$ output writes, the total I/O count is

$$
O\!\left(k^3 \cdot \frac{s^2}{B} + k^2 \cdot \frac{s^2}{B}\right) = O\!\left(\frac{n^3}{B s} + \frac{n^2}{B}\right) = O\!\left(\frac{n^3}{B\sqrt{M}} + \frac{n^2}{B}\right).
$$

## Depends on

- [The external-memory model](the-external-memory-model.md)
- [Hong–Kung red–blue I/O lower bound for classical matrix multiplication](../red-blue-pebble-game-and-io-lower-bounds/hong-kung-matrix-multiplication-red-blue-lower-bound.md)

## Proof depends on

- [The external-memory model](the-external-memory-model.md)

## Sources

- J. S. Vitter, "External Memory Algorithms and Data Structures: Dealing with Massive Data", *ACM Computing Surveys* 33(2):209–271, 2001, [doi:10.1145/384192.384193](https://doi.org/10.1145/384192.384193), Section 6, Theorem 6.1.
- M. Frigo, C. E. Leiserson, H. Prokop and S. Ramachandran, "Cache-Oblivious Algorithms", *ACM Transactions on Algorithms* 8(1):Article 4, 2012, [doi:10.1145/2071379.2071383](https://doi.org/10.1145/2071379.2071383), Section 2.
