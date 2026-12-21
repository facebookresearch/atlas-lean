# The Read-Update-Memory conjecture for access methods

The Read-Update-Memory (RUM) conjecture concerns three costs of an access method: read, update and memory overhead. Athanassoulis and coauthors use integer arrays in §2 to illustrate their hypothesis that no one design minimises all three at once.

In §3 they conjecture that imposing upper limits on any two overheads forces a lower limit on the remaining one. They do not give a formula for that limit there.

## Expansion

- Specify the class of access methods and workloads, how to aggregate the ratios over operations and storage states, and what lower bound depends on the two upper limits. Distinguish the single-medium model from the discussion of separate memory levels in §4.
- For comparisons with particular designs, specify how to translate block transfers and storage budgets into volumes of data. In particular, account for lookups that return no data before comparing a per-lookup I/O cost with read overhead. The related pages are comparison targets, not proofs of the conjecture:
  - [Write, read, and space amplification bounds for leveled versus tiered LSM-trees](lsm-tree-amplification-bounds-leveling-vs-tiering.md)
  - [Monkey optimal Bloom-filter allocation across LSM-tree levels](monkey-optimal-bloom-filter-allocation-in-lsm-trees.md)
  - [Brodal–Fagerberg update-query I/O lower bound for external-memory dictionaries](brodal-fagerberg-update-query-io-lower-bound.md)
  - [B-epsilon-tree amortized update and query I/O bounds](b-epsilon-tree-amortized-update-and-query-bounds.md)

## Depends on

- [Read overhead in the RUM model](rum-read-overhead.md)
- [Update overhead in the RUM model](rum-update-overhead.md)
- [Memory overhead in the RUM model](rum-memory-overhead.md)

## Proof depends on

None. This is a conjecture.

## Sources

- Overheads, conjecture and scope: M. Athanassoulis, M. S. Kester, L. M. Maas, R. Stoica, S. Idreos, A. Ailamaki and M. Callaghan, [*Designing Access Methods: The RUM Conjecture*](https://cs-people.bu.edu/mathan/publications/edbt16-athanassoulis.pdf), EDBT 2016, §2, PDF pp. 2–3 (ratios, hypothesis and array examples), §3, PDF p. 3 (conjecture), and §4, PDF p. 4 (memory hierarchy).
- Further reading on access methods: M. Athanassoulis and S. Idreos, [*Design Tradeoffs of Data Access Methods*](https://doi.org/10.1145/2882903.2912569), SIGMOD 2016, pp. 2195–2200 (not read; unverified).
- Further reading on LSM-trees: N. Dayan and S. Idreos, [*Dostoevsky: Better Space-Time Trade-Offs for LSM-Tree Based Key-Value Stores via Adaptive Removal of Superfluous Merging*](https://doi.org/10.1145/3183713.3196927), SIGMOD 2018, §2 (not read; unverified).
