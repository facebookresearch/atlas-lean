# SERIAL BATCHING WITH CHAINS TO MINIMIZE TOTAL COMPLETION TIME is NP-complete

The decision problem SERIAL BATCHING WITH CHAINS TO MINIMIZE TOTAL COMPLETION TIME belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [SERIAL BATCHING WITH CHAINS TO MINIMIZE TOTAL COMPLETION TIME belongs to NP](chains-serial-batching-completion-time-m.md), and [SAT reduces to SERIAL BATCHING WITH CHAINS TO MINIMIZE TOTAL COMPLETION TIME](sat-dec-poly-many-one-red-chains-serial.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [SERIAL BATCHING WITH CHAINS TO MINIMIZE TOTAL COMPLETION TIME as a decision problem](chains-serial-batching-completion-time-d.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [SERIAL BATCHING WITH CHAINS TO MINIMIZE TOTAL COMPLETION TIME belongs to NP](chains-serial-batching-completion-time-m.md)
- [SAT reduces to SERIAL BATCHING WITH CHAINS TO MINIMIZE TOTAL COMPLETION TIME](sat-dec-poly-many-one-red-chains-serial.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- S. Albers and P. Brucker, "The complexity of one-machine batching problems", Discrete Applied Mathematics 47 (1993), 87-107, doi:10.1016/0166-218X(93)90085-3 (`1|chains; s-batch|∑ Cᵢ`).
- P. Brucker, *Scheduling Algorithms*, 5th edition, Springer (2007), Sections 2.7 and 8.1 (the single machine s-batching model) and Table 8.2 (NP-hard serial batching problems), which lists `1|chains; s-batch|∑ Cᵢ` as NP-hard with the attribution to Albers and Brucker.
