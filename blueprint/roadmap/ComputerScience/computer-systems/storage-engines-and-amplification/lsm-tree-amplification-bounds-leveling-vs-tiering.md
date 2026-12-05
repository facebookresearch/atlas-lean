# Write, read, and space amplification bounds for leveled versus tiered LSM-trees

In an LSM-tree with size ratio $T \ge 2$ and $L$ levels, leveling achieves lower read and worst-case update space amplification at the expense of $\Theta(T \cdot L)$ write amplification, whereas tiering reduces write amplification to $\Theta(L)$ at the cost of $T$-fold higher unfiltered read and update space amplification.

Consider an [LSM-tree](lsm-tree-leveled-and-tiered-compaction-model.md) with block size $B \ge 1$ entries, size ratio $T \ge 2$, $L \ge 1$ disk levels, and in-memory fence pointers. Analyze write and read amplification on a workload of unique-key insertions (so entries survive to level $L$), and space amplification on an arbitrary update/overwrite workload when level $L$ is full (so obsolete versions of keys in level $L$ may reside in upper levels or parallel runs).

**Theorem (Leveling vs. Tiering Amplification Trade-off — Dayan et al.; Luo and Carey, Section 2.3, Table 1).**

1. **Leveled compaction.**
   - *Write amplification:* each entry is merged $\Theta(T)$ times per level (specifically $(T - 1)/2$ merges per level on average in Dayan et al.'s uniform-overlap model across $T$ fill steps, and at most $T$ merges per level in the worst case), giving amortized update I/O $O(T L / B)$ per entry and $\mathrm{WA}_{\mathrm{level}} = \Theta(T \cdot L)$.
   - *Unfiltered point read amplification:* at most one run per level is probed, giving $\mathrm{RA}_{\mathrm{level}} \le L$.
   - *Worst-case update space amplification:* when level $L$ is full and holds all live keys, all upper levels $1, \dots, L - 1$ together hold at most $\sum_{j=1}^{L-1} T^{-j} < \frac{1}{T - 1}$ of level $L$'s size, so $\mathrm{SA}_{\mathrm{level}} \le 1 + \frac{1}{T - 1} = O(1)$.
2. **Tiered compaction.**
   - *Write amplification:* each entry is merged at most once per level, giving amortized update I/O $O(L / B)$ per entry and $\mathrm{WA}_{\mathrm{tier}} = \Theta(L)$.
   - *Unfiltered point read amplification:* up to $T - 1$ runs per level must be probed, giving $\mathrm{RA}_{\mathrm{tier}} \le (T - 1) L$.
   - *Worst-case update space amplification:* up to $T - 1$ unmerged runs at the largest level may hold superseded versions of the same live key set, plus upper levels, yielding worst-case $\mathrm{SA}_{\mathrm{tier}} = \Theta(T)$.
3. **Coincidence at $T = 2$.** When $T = 2$, every level holds at most $T - 1 = 1$ run under tiering as well, so the two policies coincide up to constant factors ($\frac{T - 1}{2} = \frac{1}{2} = \frac{T - 1}{T}$).

## Proof sketch

In leveling, as level $i$ fills from $0$ to $T M_{i-1}$ via $T$ sequential batches of size $M_{i-1}$ (indexed $k = 1, \dots, T$), the $k$-th batch participates in $T - k$ subsequent intra-level merges at level $i$ before being pushed to level $i + 1$; averaging $(T - k)$ over $k = 1, \dots, T$ yields $(T - 1)/2$ merges per level, costing $O(TL / B)$ sequential I/Os per entry across $L$ levels. In tiering, $T$ runs accumulate passively at level $i$ and trigger a single $T$-way merge into level $i + 1$, so each entry is written once per level, costing $O(L / B)$ I/Os per entry. Point lookup probes at most $1$ run per level in leveling ($\le L$ I/Os) and at most $T - 1$ runs per level in tiering ($\le (T - 1) L$ I/Os) using in-memory fence pointers. Under arbitrary overwrites when level $L$ holds the live dataset of size $M_L$, the geometric sum $\sum_{i=1}^{L-1} M_i = M_L \sum_{j=1}^{L-1} T^{-j} < M_L / (T - 1)$ bounds leveled space overhead by $1 + 1/(T - 1)$, whereas $T - 1$ duplicate runs at level $L$ allow $\Theta(T)$ space amplification in tiering.

## Depends on

- [Log-structured merge-tree model and leveled versus tiered compaction](lsm-tree-leveled-and-tiered-compaction-model.md)
- [External-memory B-tree I/O complexity and random-write amplification](btree-external-memory-io-and-write-amplification.md)

## Proof depends on

- [Log-structured merge-tree model and leveled versus tiered compaction](lsm-tree-leveled-and-tiered-compaction-model.md)

## Sources

- N. Dayan, M. Athanassoulis and S. Idreos, "Monkey: Optimal Navigable Key-Value Store", *Proceedings of ACM SIGMOD '17*, 2017, pp. 79–94, [doi:10.1145/3035918.3064054](https://doi.org/10.1145/3035918.3064054), Section 4.2, Equations (3) and (10).
- C. Luo and M. J. Carey, "LSM-Based Storage Techniques: A Survey", *The VLDB Journal* 29(1):393–418, 2020, [doi:10.1007/s00778-019-00555-y](https://doi.org/10.1007/s00778-019-00555-y), Section 2.3, Table 1.
