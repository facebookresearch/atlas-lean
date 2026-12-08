# SERIAL BATCHING WITH CHAINS AND UNIT TIMES, WEIGHTED COMPLETION TIME is NP-complete

The decision problem SERIAL BATCHING WITH CHAINS AND UNIT TIMES, WEIGHTED COMPLETION TIME belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [SERIAL BATCHING WITH CHAINS AND UNIT PROCESSING TIMES TO MINIMIZE TOTAL WEIGHTED COMPLETION TIME belongs to NP](chains-unit-serial-batching-weighted-com-4-2.md), and [SAT reduces to SERIAL BATCHING WITH CHAINS AND UNIT PROCESSING TIMES TO MINIMIZE TOTAL WEIGHTED COMPLETION TIME](sat-dec-poly-many-one-red-chains-unit-se.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [SERIAL BATCHING WITH CHAINS AND UNIT TIMES, WEIGHTED COMPLETION TIME as a decision problem](chains-unit-serial-batching-weighted-com-3.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [SERIAL BATCHING WITH CHAINS AND UNIT PROCESSING TIMES TO MINIMIZE TOTAL WEIGHTED COMPLETION TIME belongs to NP](chains-unit-serial-batching-weighted-com-4-2.md)
- [SAT reduces to SERIAL BATCHING WITH CHAINS AND UNIT PROCESSING TIMES TO MINIMIZE TOTAL WEIGHTED COMPLETION TIME](sat-dec-poly-many-one-red-chains-unit-se.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- S. Albers and P. Brucker, "The complexity of one-machine batching problems", Discrete Applied Mathematics 47 (1993), 87-107, doi:10.1016/0166-218X(93)90085-3 (`1|chains; pⱼ = 1; s-batch|∑ wⱼCⱼ`).
- P. Brucker, *Scheduling Algorithms*, 4th ed., Springer (2004), Sections 2.7 and 8.1 (the s-batching model) and the table of NP-hard single machine s-batching problems, which lists `1|chains; pⱼ = 1; s-batch|∑ wⱼCⱼ` as NP-hard in the strong sense (Albers and Brucker).
- P. Brucker and S. Knust, *Complexity results for scheduling problems*, http://www2.informatik.uni-osnabrueck.de/knust/class/ (serial batching problems).
