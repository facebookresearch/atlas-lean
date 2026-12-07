# TWO MULTI-PURPOSE PARALLEL MACHINES WITH RELEASE DATES, TOTAL COMPLETION TIME is NP-complete

The decision problem TWO MULTI-PURPOSE PARALLEL MACHINES WITH RELEASE DATES, TOTAL COMPLETION TIME belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MPM PARALLEL MACHINES `PMPM2|rᵢ|ΣCᵢ` belongs to NP](multipurpose-parallel-two-machines-relea-4-2.md), and [SAT reduces to MPM PARALLEL MACHINES `PMPM2|rᵢ|ΣCᵢ`](sat-dec-poly-many-one-red-multipurpose-p-6.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [TWO MULTI-PURPOSE PARALLEL MACHINES WITH RELEASE DATES, TOTAL COMPLETION TIME as a decision problem](multipurpose-parallel-two-machines-relea-3.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MPM PARALLEL MACHINES `PMPM2|rᵢ|ΣCᵢ` belongs to NP](multipurpose-parallel-two-machines-relea-4-2.md)
- [SAT reduces to MPM PARALLEL MACHINES `PMPM2|rᵢ|ΣCᵢ`](sat-dec-poly-many-one-red-multipurpose-p-6.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- P. Brucker, *Scheduling Algorithms*, 5th ed., Springer (2007), doi:10.1007/978-3-540-69516-5, Chapter 10 (multi-purpose machines).
- P. Brucker and S. Knust, *Complexity results for scheduling problems*, http://www2.informatik.uni-osnabrueck.de/knust/class/, class "Parallel machine problems with multi-purpose machines", which lists `PMPM2|r_i|ΣC_i` as minimal NP-hard in the strong sense ("Single-machine problem").
- J. K. Lenstra, A. H. G. Rinnooy Kan and P. Brucker, "Complexity of machine scheduling problems", Annals of Discrete Mathematics 1 (1977), 343-362, doi:10.1016/S0167-5060(08)70743-X (the single-machine problem `1|r_j|ΣC_j`).
