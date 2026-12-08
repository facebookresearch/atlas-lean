# Log-structured merge-tree model and leveled versus tiered compaction

A log-structured merge-tree (LSM-tree) buffers incoming writes in memory and flushes them sequentially into exponentially growing sorted runs on disk across $L$ levels, trading write, read, and space amplification via its size ratio $T$ and merge policy.

Consider an LSM-tree in the [external-memory model](../../../algorithmic-models-and-classical-problems/parallel-and-memory-hierarchy-algorithms/external-memory-algorithms/the-external-memory-model.md) with block size $B \ge 1$ entries, an in-memory write buffer of capacity $M_0 \ge B$ entries (level $0$), an integer size ratio $T \ge 2$, and $L \ge 1$ on-disk levels $1, 2, \dots, L$ where level $i$ has maximum capacity $M_i = M_0 \cdot T^i$ entries. For a dataset of $N \ge M_0$ entries, the number of disk levels satisfies

$$
L = \left\lceil \log_T\!\left(\frac{N (T - 1)}{M_0 \cdot T} + 1\right) \right\rceil = \Theta\!\left(1 + \log_T \frac{N}{M_0}\right).
$$

Each level stores sorted runs (indexed in memory by fence pointers so probing a run costs at most $1$ disk read I/O when no Bloom filter rules it out). Two canonical compaction policies govern merges from level $i - 1$ into level $i$:

- **Leveled compaction.** Each level $i \in \{1, \dots, L\}$ holds at most **one** sorted run of non-overlapping key ranges; whenever level $i - 1$ fills, its run is sort-merged with the overlapping portion of level $i$'s single run.
- **Tiered compaction.** Each level $i \in \{1, \dots, L\}$ holds up to $T - 1$ independent sorted runs of size $M_{i-1}$; whenever a $T$-th run arrives at level $i$, all $T$ runs are sort-merged once into a single run pushed down to level $i + 1$.

Three dimensionless amplification metrics quantify storage-engine efficiency: *write amplification* ($\mathrm{WA}$, physical bytes written to disk per logical byte ingested), *point/range read amplification* ($\mathrm{RA}$, disk I/Os per lookup), and *space amplification* ($\mathrm{SA}$, physical disk space occupied divided by the logical size of live unique keys).

## Depends on

- [The external-memory model](../../../algorithmic-models-and-classical-problems/parallel-and-memory-hierarchy-algorithms/external-memory-algorithms/the-external-memory-model.md)
- [External merge sort](../../../algorithmic-models-and-classical-problems/parallel-and-memory-hierarchy-algorithms/external-memory-algorithms/external-merge-sort.md)

## Proof depends on

- [The external-memory model](../../../algorithmic-models-and-classical-problems/parallel-and-memory-hierarchy-algorithms/external-memory-algorithms/the-external-memory-model.md)

## Sources

- P. O'Neil, E. Cheng, D. Gawlick and E. O'Neil, "The Log-Structured Merge-Tree (LSM-Tree)", *Acta Informatica* 33(4):351–385, 1996, [doi:10.1007/s002360050048](https://doi.org/10.1007/s002360050048), Sections 2–3.
- N. Dayan, M. Athanassoulis and S. Idreos, "Monkey: Optimal Navigable Key-Value Store", *Proceedings of ACM SIGMOD '17*, 2017, pp. 79–94, [doi:10.1145/3035918.3064054](https://doi.org/10.1145/3035918.3064054), Section 2.
- C. Luo and M. J. Carey, "LSM-Based Storage Techniques: A Survey", *The VLDB Journal* 29(1):393–418, 2020, [doi:10.1007/s00778-019-00555-y](https://doi.org/10.1007/s00778-019-00555-y), Sections 2–3.
