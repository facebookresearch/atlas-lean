# PARALLEL PROCESSOR TOTAL FLOW TIME is NP-complete

The decision problem [PARALLEL PROCESSOR TOTAL FLOW TIME](parallel-processor-total-flow-time-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [PARALLEL PROCESSOR TOTAL FLOW TIME belongs to NP](parallel-processor-total-flow-time-mem-n.md), and [SAT reduces to PARALLEL PROCESSOR TOTAL FLOW TIME](sat-dec-poly-many-one-red-parallel-proce.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Parallel Processor Total Flow Time Dec](parallel-processor-total-flow-time-dec.md)
- [NP-complete decision problems](../../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [PARALLEL PROCESSOR TOTAL FLOW TIME belongs to NP](parallel-processor-total-flow-time-mem-n.md)
- [SAT reduces to PARALLEL PROCESSOR TOTAL FLOW TIME](sat-dec-poly-many-one-red-parallel-proce.md)
- [Cook–Levin theorem](../../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- P. Crescenzi and V. Kann (eds.), *A compendium of NP optimization problems* (web edition, 2000), problem MINIMUM PARALLEL PROCESSOR TOTAL FLOW TIME (decision version).
- J. K. Lenstra, A. H. G. Rinnooy Kan and P. Brucker, "Complexity of machine scheduling problems", Annals of Discrete Mathematics 1 (1977), 343-362, doi:10.1016/S0167-5060(08)70743-X (the case `m = 1`, `1|rⱼ|∑ Cⱼ`, is strongly NP-hard).
