# Hong–Kung red–blue I/O lower bound for classical matrix multiplication

Any classical $n \times n$ matrix-multiplication DAG evaluated in the red–blue pebble game with $S$ red pebbles performs $\Omega(n^3 / \sqrt{S})$ I/O operations.

Let $G_{\mathrm{MM}}(n)$ be any computation DAG for multiplying two $n \times n$ matrices $A$ and $B$ via the $n^3$ distinct elementary products $A_{ik} B_{kj}$ ($1 \le i, j, k \le n$) summed into $C_{ij} = \sum_{k=1}^n A_{ik} B_{kj}$ with disjoint summation trees (Hong and Kung's independent evaluation of multivariate expressions, Section 6). Let $S \ge 3$ be the number of red pebbles.

**Theorem (Hong–Kung, Corollary 6.2).** The minimum I/O cost in the [Hong–Kung red–blue pebble game](hong-kung-red-blue-pebble-game.md) satisfies $Q\bigl(G_{\mathrm{MM}}(n), S\bigr) \cdot \sqrt{S} = \Omega(n^3)$, that is,

$$
Q\bigl(G_{\mathrm{MM}}(n), S\bigr) = \Omega\!\left(\frac{n^3}{\sqrt{S}}\right).
$$

## Remarks

With the constant $(2S)^{3/2}$ of the linked block bound, the same argument gives $Q \ge n^3/(2\sqrt{2}\sqrt{S}) - S$ for $n^3 > 2\sqrt{2}\, S^{3/2}$; this explicit form is derived here and is not stated by Hong and Kung.

## Proof sketch

By the [block bound](matrix-multiplication-partition-block-bound.md), every $2S$-partition has at least $n^3/(c\, S^{3/2})$ subsets, and [Hong–Kung's $S$-partition theorem](hong-kung-s-partition-io-lower-bound.md) gives $Q \ge S(P(2S) - 1)$.

## Depends on

- [Hong–Kung red–blue pebble game](hong-kung-red-blue-pebble-game.md)
- [S-partition, dominator set, and minimum set of a computation DAG](s-partition-of-a-computation-dag.md)
- [Hong–Kung S-partition I/O lower bound theorem](hong-kung-s-partition-io-lower-bound.md)

## Proof depends on

- [Hong–Kung S-partition I/O lower bound theorem](hong-kung-s-partition-io-lower-bound.md)
- [Product vertices in a block of a 2S-partition of matrix multiplication](matrix-multiplication-partition-block-bound.md)

## Sources

- J.-W. Hong and H. T. Kung, "I/O Complexity: The Red-Blue Pebble Game", *Proceedings of the 13th Annual ACM Symposium on Theory of Computing (STOC '81)*, 1981, pp. 326–333, [doi:10.1145/800076.802486](https://doi.org/10.1145/800076.802486), Section 6, Corollary 6.2.
- D. Irony, S. Toledo and A. Tiskin, "Communication Lower Bounds for Distributed-Memory Matrix Multiplication", *Journal of Parallel and Distributed Computing* 64(9):1017–1026, 2004, [doi:10.1016/j.jpdc.2004.03.021](https://doi.org/10.1016/j.jpdc.2004.03.021), Lemma 2.1 and Lemma 2.2.
