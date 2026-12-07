# TWO MULTI-PURPOSE PARALLEL MACHINES WITH CHAINS, TOTAL COMPLETION TIME is NP-complete

The decision problem TWO MULTI-PURPOSE PARALLEL MACHINES WITH CHAINS, TOTAL COMPLETION TIME belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [`PMPM2|chains|ΣC_i` belongs to NP](multipurpose-parallel-two-machines-chain-6-2.md), and [SAT reduces to `PMPM2|chains|ΣC_i`](sat-dec-poly-many-one-red-multipurpose-p-5.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [TWO MULTI-PURPOSE PARALLEL MACHINES WITH CHAINS, TOTAL COMPLETION TIME as a decision problem](multipurpose-parallel-two-machines-chain-5.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [`PMPM2|chains|ΣC_i` belongs to NP](multipurpose-parallel-two-machines-chain-6-2.md)
- [SAT reduces to `PMPM2|chains|ΣC_i`](sat-dec-poly-many-one-red-multipurpose-p-5.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- J. Du, J. Y.-T. Leung and G. H. Young, "Scheduling chain-structured tasks to minimize makespan and mean flow time", Information and Computation 92 (1991), 219-236, doi:10.1016/0890-5401(91)90009-Q.
- P. Brucker, *Scheduling Algorithms*, 5th ed., Springer (2007), Chapter 10 (multi-purpose machines).
- P. Brucker and S. Knust, *Complexity results for scheduling problems*, class "Multipurpose machine problems" (`PMPM2|chains|ΣC_i`, minimal NP-hard in the strong sense, credited to Du et al. (1991)).
