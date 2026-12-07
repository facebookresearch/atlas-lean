# TWO-MACHINE MULTIPROCESSOR TASK FLOW SHOP WITH UNIT TIMES AND CHAINS, MINIMIZING LATE JOBS is NP-complete

The decision problem TWO-MACHINE MULTIPROCESSOR TASK FLOW SHOP WITH UNIT TIMES AND CHAINS, MINIMIZING LATE JOBS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MPT FLOW SHOP FMPT2|chains;p_ij=1|ΣU_i belongs to NP](mpt-flow-shop-two-machines-unit-chains-l-2-2.md), and [SAT reduces to MPT FLOW SHOP FMPT2|chains;p_ij=1|ΣU_i](sat-dec-poly-many-one-red-mpt-flow-shop.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [TWO-MACHINE MULTIPROCESSOR TASK FLOW SHOP WITH UNIT TIMES AND CHAINS, MINIMIZING LATE JOBS as a decision problem](mpt-flow-shop-two-machines-unit-chains-l.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MPT FLOW SHOP FMPT2|chains;p_ij=1|ΣU_i belongs to NP](mpt-flow-shop-two-machines-unit-chains-l-2-2.md)
- [SAT reduces to MPT FLOW SHOP FMPT2|chains;p_ij=1|ΣU_i](sat-dec-poly-many-one-red-mpt-flow-shop.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- P. Brucker, *Scheduling Algorithms*, 5th ed., Springer (2007), doi:10.1007/978-3-540-69516-5, Chapter 11 (the MPT flow-shop model).
- P. Brucker and S. Knust, *Complexity results for scheduling problems*, http://www2.informatik.uni-osnabrueck.de/knust/class/, class "Shop problems with multiprocessor tasks", which lists `FMPT2|chains;p_ij=1|ΣU_i` as minimal NP-hard in the strong sense ("Single-machine problem").
- J. K. Lenstra and A. H. G. Rinnooy Kan, "Complexity results for scheduling chains on a single machine", European Journal of Operational Research 4 (1980), 270-275, doi:10.1016/0377-2217(80)90111-3, Theorem 1 (the single-machine problem `1|chains;p_j=1|ΣU_j`).
