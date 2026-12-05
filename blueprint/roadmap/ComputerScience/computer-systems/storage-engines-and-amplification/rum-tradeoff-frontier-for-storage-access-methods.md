# Read-Update-Memory (RUM) trade-off model and conjecture

The Read–Update–Memory (RUM) conjecture posits that no storage access method can simultaneously achieve optimal read overhead, update overhead, and space/memory overhead: reducing any two of the three dimensions incurs a penalty in the third.

Athanassoulis, Kester, Maas, Stoica, Idreos, Ailamaki, and Callaghan (EDBT 2016) formulate the *RUM conjecture* for general key-value and index access methods as a three-way trade-off among:

- **Read overhead (RO):** I/Os or work required to answer point and range queries;
- **Update overhead (UO):** write amplification and I/Os required to ingest insertions, updates, and deletions; and
- **Memory / space overhead (MO):** auxiliary in-memory metadata (fence pointers, Bloom filters, write buffers) plus on-disk space amplification from uncompacted versions or underfilled pages.

While the general three-way RUM conjecture across arbitrary storage models remains an open conjecture rather than a proved theorem, concrete quantitative trade-offs for specific access-method families are established by the [Brodal–Fagerberg update–query lower bound](brodal-fagerberg-update-query-io-lower-bound.md), the [leveled vs. tiered LSM-tree upper bounds](lsm-tree-amplification-bounds-leveling-vs-tiering.md), and the [Monkey optimal Bloom-filter tuning](monkey-optimal-bloom-filter-allocation-in-lsm-trees.md).

## Expansion

This frontier umbrella node organizes the RUM storage trade-off framework and decomposes into the following atomic components:

- **Unified access-method cost model:** define read overhead, update overhead, and disk/RAM space overhead over a common I/O and bit-memory model.
- **LSM-tree design-space Pareto theorems:** prove exact conditions under which $B^\varepsilon$-trees, Monkey-tuned LSM-trees, and Dostoevsky lazy-leveling occupy distinct regions of the $(\mathrm{RO}, \mathrm{UO}, \mathrm{MO})$ frontier (Dayan and Idreos, SIGMOD 2018).
- **Space-amplification vs. update/query lower bounds:** identify specific restricted storage models in which provable three-way lower bounds hold across RO, UO, and MO.

## Depends on

- [Write, read, and space amplification bounds for leveled versus tiered LSM-trees](lsm-tree-amplification-bounds-leveling-vs-tiering.md)
- [Monkey optimal Bloom-filter allocation across LSM-tree levels](monkey-optimal-bloom-filter-allocation-in-lsm-trees.md)
- [Brodal–Fagerberg update-query I/O lower bound for external-memory dictionaries](brodal-fagerberg-update-query-io-lower-bound.md)
- [B-epsilon-tree amortized update and query I/O bounds](b-epsilon-tree-amortized-update-and-query-bounds.md)

## Proof depends on

- [Brodal–Fagerberg update-query I/O lower bound for external-memory dictionaries](brodal-fagerberg-update-query-io-lower-bound.md)
- [Write, read, and space amplification bounds for leveled versus tiered LSM-trees](lsm-tree-amplification-bounds-leveling-vs-tiering.md)

## Sources

- M. Athanassoulis, M. S. Kester, L. M. Maas, R. Stoica, S. Idreos, A. Ailamaki and M. Callaghan, "Designing Access Methods: The RUM Conjecture", *Proceedings of the 19th International Conference on Extending Database Technology (EDBT '16)*, 2016, pp. 461–466, [https://cs-people.bu.edu/mathan/publications/edbt16-athanassoulis.pdf](https://cs-people.bu.edu/mathan/publications/edbt16-athanassoulis.pdf), Sections 2–3.
- M. Athanassoulis and S. Idreos, "Design Tradeoffs of Data Access Methods", *Proceedings of ACM SIGMOD '16*, 2016, pp. 2195–2200, [doi:10.1145/2882903.2912569](https://doi.org/10.1145/2882903.2912569).
- N. Dayan and S. Idreos, "Dostoevsky: Better Space-Time Trade-Offs for LSM-Tree Based Key-Value Stores via Adaptive Removal of Superfluous Merging", *Proceedings of ACM SIGMOD '18*, 2018, pp. 505–520, [doi:10.1145/3183713.3196927](https://doi.org/10.1145/3183713.3196927), Section 2.
