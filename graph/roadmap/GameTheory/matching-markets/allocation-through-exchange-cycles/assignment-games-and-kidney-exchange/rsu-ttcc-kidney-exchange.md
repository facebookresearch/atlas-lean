# Top trading cycles and chains for kidney exchange

The top trading cycles and chains mechanism for kidney exchange with a waiting-list option is Pareto efficient and strategy-proof under a suitable chain selection rule.

**Setting.** A finite set of patient-donor pairs; each patient has a strict preference over the kidneys of compatible donors in the pool and the option $w$ of priority on the deceased-donor waiting list. In TTCC each remaining patient points to her favorite remaining kidney or to $w$, each kidney points to its paired patient, and cycles are executed; when no cycle exists, a $w$-chain (a path ending at $w$) is chosen by a chain selection rule. The patients of a chosen chain are assigned for good and point no more. If the rule keeps the chain in the procedure, the one kidney of the chain that is not yet assigned stays available to the remaining patients: a later path that reaches this kidney is continued along the fixed chain to $w$, but the chain is not chosen again as a new one. Pairs are ordered by a fixed priority list.

**Theorem (Roth, Sonmez and Unver 2004).** Under the chain selection rule that chooses the $w$-chain starting at the highest-priority pair and keeps it in the procedure until termination, TTCC is Pareto efficient and strategy-proof: no patient-donor pair gains by misreporting the patient's preferences.

The source also identifies which other chain selection rules preserve efficiency and which preserve strategy-proofness.

## Expansion

- Show that cycles always exist when no $w$-chain is needed and that chains are well defined in the pointing graph.
- Efficiency: rules keeping selected chains available ensure no later Pareto improvement uses removed kidneys.
- Strategy-proofness: a patient's report cannot affect cycles formed before she is pointed to, as in top trading cycles.

## Depends on

- [Kidney exchange pools, allocations and individual rationality](../multi-hospital-kidney-exchange/kidney-exchange-pools-allocations-and-individual-rationality.md)

## Proof depends on

None.

## Sources

- [Roth, Sonmez and Unver, Kidney Exchange, The Quarterly Journal of Economics 119 (2004), 457-488](https://doi.org/10.1162/0033553041382157)
