# TWO-MACHINE MULTI-PURPOSE FLOW SHOP WITH UNIT TIMES AND CHAINS, MINIMIZING TOTAL TARDINESS is NP-complete

The decision problem TWO-MACHINE MULTI-PURPOSE FLOW SHOP WITH UNIT TIMES AND CHAINS, MINIMIZING TOTAL TARDINESS belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MPM FLOW SHOP FMPM2|chains;p_ij=1|ΣT_i belongs to NP](mpm-flow-shop-two-machines-unit-chains-t-2-2.md), and [SAT reduces to MPM FLOW SHOP FMPM2|chains;p_ij=1|ΣT_i](sat-dec-poly-many-one-red-mpm-flow-shop-2.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [TWO-MACHINE MULTI-PURPOSE FLOW SHOP WITH UNIT TIMES AND CHAINS, MINIMIZING TOTAL TARDINESS as a decision problem](mpm-flow-shop-two-machines-unit-chains-t.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MPM FLOW SHOP FMPM2|chains;p_ij=1|ΣT_i belongs to NP](mpm-flow-shop-two-machines-unit-chains-t-2-2.md)
- [SAT reduces to MPM FLOW SHOP FMPM2|chains;p_ij=1|ΣT_i](sat-dec-poly-many-one-red-mpm-flow-shop-2.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- P. Brucker, *Scheduling Algorithms*, 5th ed., Springer (2007), doi:10.1007/978-3-540-69516-5, Chapter 10 (the MPM flow-shop model).
- P. Brucker and S. Knust, *Complexity results for scheduling problems*, http://www2.informatik.uni-osnabrueck.de/knust/class/, class "Shop problems with multipurpose machines", which lists `FMPM2|chains;p_ij=1|ΣT_i` as minimal NP-hard in the strong sense ("Single-machine problem").
- J. Y.-T. Leung and G. H. Young, "Minimizing total tardiness on a single machine with precedence constraints", ORSA Journal on Computing 2 (1990), 346-352, doi:10.1287/ijoc.2.4.346 (the single-machine problem `1|chains;p_j=1|ΣT_j`).
