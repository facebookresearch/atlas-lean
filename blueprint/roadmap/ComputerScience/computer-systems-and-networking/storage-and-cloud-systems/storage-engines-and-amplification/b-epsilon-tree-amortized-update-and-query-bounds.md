# B-epsilon-tree amortized update and query I/O bounds

A $B^\varepsilon$-tree ($\varepsilon \in (0, 1]$) allocates a fraction of each internal disk block to pivots of degree $\Theta(B^\varepsilon)$ and the remainder to a pending-update buffer, spanning the update–query trade-off frontier continuously between write-optimized trees and standard B-trees.

Consider the [external-memory model](../../../algorithmic-models-and-classical-problems/parallel-and-memory-hierarchy-algorithms/external-memory-algorithms/the-external-memory-model.md) with block size $B \ge 2$ and internal memory size $M \ge 2B$, storing $N > M$ key-value entries, and fix a tuning parameter $\varepsilon \in (0, 1]$ such that $B^\varepsilon \ge 2$. A *$B^\varepsilon$-tree* (Brodal and Fagerberg's buffered B-tree) is a balanced multiway search tree in which:

- leaves hold $\Theta(B)$ entries;
- for $\varepsilon \in (0, 1)$, internal nodes (except the root) have degree $\Theta(B^\varepsilon)$ and store $\Theta(B^\varepsilon)$ pivots together with an update buffer of size $\Theta(B - B^\varepsilon) = \Theta(B)$ inside $O(1)$ blocks (at the endpoint $\varepsilon = 1$, buffers vanish and the structure reduces to a standard [B-tree](btree-external-memory-io-and-write-amplification.md)); and
- updates enter the root buffer and flush downward in batches to the child receiving the most buffered messages whenever a node's buffer overflows.

**Theorem (Bender et al. 2015, Table 1; with the top-of-tree caching of Brodal and Fagerberg, Section 3.1).** With the top $O(M)$ entries held in internal memory, a $B^\varepsilon$-tree ($\varepsilon \in (0, 1]$) supports:

**1. Point and range queries.** Worst-case point queries in

$$
O\!\left(\frac{1}{\varepsilon} \log_B \frac{N}{M}\right)
$$

I/Os (and range queries of $K$ keys in $O\bigl(\frac{1}{\varepsilon} \log_B \frac{N}{M} + \frac{K}{B}\bigr)$ I/Os).

**2. Amortized updates.** Insertions and deletions in amortized

$$
O\!\left(\frac{1}{\varepsilon B^{1 - \varepsilon}} \log_B \frac{N}{M}\right)
$$

I/Os per update. At $\varepsilon = 1$, this recovers the standard [B-tree](btree-external-memory-io-and-write-amplification.md) bounds $O(\log_B(N/M))$ for both queries and updates; at $\varepsilon = 1/2$, amortized update I/Os drop by a factor of $\Theta(\sqrt{B})$ while point queries remain $O(\log_B(N/M))$.

## Proof sketch

With branching factor $\Theta(B^\varepsilon)$, the tree height above the memory-resident top levels is $h = O\bigl(\frac{1}{\varepsilon} \log_B(N/M)\bigr)$. A point query inspects one $O(1)$-block node (pivots plus buffer) at each level along a single root-to-leaf path, taking $O(h)$ I/Os. For $\varepsilon \in (0, 1)$, whenever an internal node's $\Theta(B)$-sized buffer overflows, by the pigeonhole principle over its $\Theta(B^\varepsilon)$ children, some child receives a batch of at least $\Omega(B / B^\varepsilon) = \Omega(B^{1-\varepsilon})$ updates in $O(1)$ I/Os. Each update traverses at most $h$ levels from root to leaf, so its amortized I/O cost is

$$
O\!\left(\frac{h}{B^{1 - \varepsilon}}\right) = O\!\left(\frac{1}{\varepsilon B^{1 - \varepsilon}} \log_B \frac{N}{M}\right).
$$

## Depends on

- [External-memory B-tree I/O complexity and random-write amplification](btree-external-memory-io-and-write-amplification.md)

## Proof depends on

- [External-memory B-tree I/O complexity and random-write amplification](btree-external-memory-io-and-write-amplification.md)
- [The external-memory model](../../../algorithmic-models-and-classical-problems/parallel-and-memory-hierarchy-algorithms/external-memory-algorithms/the-external-memory-model.md)

## Sources

- G. S. Brodal and R. Fagerberg, "Lower Bounds for External Memory Dictionaries", *Proceedings of the 14th Annual ACM-SIAM Symposium on Discrete Algorithms (SODA '03)*, 2003, pp. 546–554, [https://cs.au.dk/~gerth/papers/soda03.pdf](https://cs.au.dk/~gerth/papers/soda03.pdf), Section 3.1 (caching the top of the tree) and Section 3.4 (B-trees with buffers, whose bounds are stated with degree $\Theta(\delta/\log N)$).
- M. A. Bender, M. Farach-Colton, W. Jannen, R. Johnson, B. C. Kuszmaul, D. E. Porter, J. Yuan and Y. Zhan, "An Introduction to $B^\varepsilon$-Trees and Write-Optimization", *USENIX ;login:* 40(5):22–28, 2015, <https://www.usenix.org/publications/login/oct15/bender>, sections "$B^\varepsilon$-trees" and "Performance Analysis", Table 1.
