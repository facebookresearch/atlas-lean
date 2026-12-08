# External-memory B-tree I/O complexity and random-write amplification

A B-tree of minimum degree $t = \Theta(B)$ storing $N$ key-value entries in disk blocks of capacity $B$ achieves $O(\log_B N)$ point-query and $O(\log_B N + K/B)$ range-scan I/Os, while random single-entry in-place updates incur $\Theta(B)$ amortized byte-level write amplification (and $O(B \log_B N)$ worst-case on a full split cascade).

Consider an ordered [B-tree](../../../data-structures/b-trees-skip-lists-and-adaptive-trees/b-tree/is-btree.md) in the [external-memory model](../../../algorithmic-models-and-classical-problems/parallel-and-memory-hierarchy-algorithms/external-memory-algorithms/the-external-memory-model.md) whose disk pages store at most $2t - 1 = \Theta(B)$ entries of fixed size $E$ bytes (with minimum degree $t \ge 2$ and block size $B = 2t - 1$), storing $N \ge B$ entries with internal memory $M \ge B$.

**Theorem (B-Tree I/O Complexity, Write Amplification, and Space Bound).**

1. **Height and query I/Os.** Counting edges from root to leaf, the tree height satisfies $h \le \lfloor \log_t((N + 1)/2) \rfloor = O(\log_B N)$. Every point lookup requires at most $h + 1 = O(\log_B N)$ block reads (or $O(1 + \log_B(N/M))$ when the top $O(M)$ entries are cached in memory), and every range scan returning $K \ge 0$ consecutive entries in a B$^+$-tree with linked leaves requires $O(\log_B N + K / B)$ block reads (since each non-root leaf holds at least $t - 1 = \Omega(B)$ entries).
2. **Update I/Os and write amplification.** Every single-key insertion or deletion performs $O(\log_B N)$ I/Os in the worst case. Because secondary storage writes whole $B$-entry pages even when a single entry changes, a random single-entry update to a cold leaf writes at least one $B$-entry page ($\Theta(B)$ byte write amplification amortized across insertions when splits are amortized, and $O(B \log_B N)$ worst-case when splits cascade from leaf to root).
3. **Space amplification.** Because every non-root node holds at least $t - 1$ keys out of its capacity $2t - 1$, the fill factor of non-root nodes is at least $(t - 1)/(2t - 1) \ge 1/3$ (approaching $1/2$ as $t \to \infty$), so the non-root pages have space amplification at most $\frac{2t - 1}{t - 1} = 2 + \frac{1}{t - 1}$; the root, which may hold a single key, adds at most one page, so the space amplification of the whole tree is at most $\frac{2t - 1}{t - 1} + \frac{2t - 1}{N} = O(1)$.

## Proof sketch

Every non-root node of a B-tree of minimum degree $t \ge 2$ has at least $t - 1$ keys and $t$ children, so a tree of edge-height $h \ge 1$ holds at least $1 + 2(t^h - 1)$ keys, giving $h \le \log_t((N + 1)/2) = O(\log_B N)$ (matching [B-tree height](../../../data-structures/b-trees-skip-lists-and-adaptive-trees/b-tree/tree-height.md) up to the $+1$ node-vs-edge convention). Descending from root to leaf reads $h + 1$ blocks, and scanning $K$ adjacent entries across linked leaves holding at least $t - 1$ entries each reads at most $\lceil K / (t - 1) \rceil + 2 = O(K / B + 1)$ leaf blocks. For random updates targeting uncached leaves, each update dirties and flushes at least one full $B$-entry page of $B \cdot E$ bytes for $E$ logical bytes ($\Theta(B)$ amortized byte write amplification, and at most $O(\log_B N)$ pages on a full root-to-leaf split cascade). There are at most $1 + (N - 1)/(t - 1)$ pages, since every non-root page holds at least $t - 1$ keys, so the $2t - 1$ slots per page give space amplification at most $\frac{2t - 1}{N}\bigl(1 + \frac{N - 1}{t - 1}\bigr) \le \frac{2t - 1}{t - 1} + \frac{2t - 1}{N}$.

## Depends on

- [B-trees of a given minimum degree](../../../data-structures/b-trees-skip-lists-and-adaptive-trees/b-tree/is-btree.md)
- [Height of a B-tree along first children](../../../data-structures/b-trees-skip-lists-and-adaptive-trees/b-tree/tree-height.md)
- [The external-memory model](../../../algorithmic-models-and-classical-problems/parallel-and-memory-hierarchy-algorithms/external-memory-algorithms/the-external-memory-model.md)

## Proof depends on

- [B-trees of a given minimum degree](../../../data-structures/b-trees-skip-lists-and-adaptive-trees/b-tree/is-btree.md)
- [Height of a B-tree along first children](../../../data-structures/b-trees-skip-lists-and-adaptive-trees/b-tree/tree-height.md)
- [The external-memory model](../../../algorithmic-models-and-classical-problems/parallel-and-memory-hierarchy-algorithms/external-memory-algorithms/the-external-memory-model.md)

## Sources

- R. Bayer and E. McCreight, "Organization and Maintenance of Large Ordered Indexes", *Acta Informatica* 1(3):173–189, 1972, [doi:10.1007/BF00288683](https://doi.org/10.1007/BF00288683), Section 3.
- D. Comer, "The Ubiquitous B-Tree", *ACM Computing Surveys* 11(2):121–137, 1979, [doi:10.1145/356770.356776](https://doi.org/10.1145/356770.356776), Sections 2–3.
- G. S. Brodal and R. Fagerberg, "Lower Bounds for External Memory Dictionaries", *Proceedings of the 14th Annual ACM-SIAM Symposium on Discrete Algorithms (SODA '03)*, 2003, pp. 546–554, [https://cs.au.dk/~gerth/papers/soda03.pdf](https://cs.au.dk/~gerth/papers/soda03.pdf), Section 3.1.
- M. A. Bender, M. Farach-Colton, W. Jannen, R. Johnson, B. C. Kuszmaul, D. E. Porter, J. Yuan and Y. Zhan, "An Introduction to $B^\varepsilon$-Trees and Write-Optimization", *USENIX ;login:* 40(5):22–28, 2015, <https://www.usenix.org/publications/login/oct15/bender>, Sections "Write optimization" and "The Impact of Node Size (B) on Performance".
