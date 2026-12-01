# PARALLEL PROCESSOR TOTAL FLOW TIME is NP-complete

The decision problem [PARALLEL PROCESSOR TOTAL FLOW TIME](parallel-processor-total-flow-time-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [PARALLEL PROCESSOR TOTAL FLOW TIME belongs to NP](parallel-processor-total-flow-time-mem-n.md), and [SAT reduces to PARALLEL PROCESSOR TOTAL FLOW TIME](sat-dec-poly-many-one-red-parallel-proce.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Parallel Processor Total Flow Time Dec](parallel-processor-total-flow-time-dec.md)
- [NP-complete decision problems](../../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [PARALLEL PROCESSOR TOTAL FLOW TIME belongs to NP](parallel-processor-total-flow-time-mem-n.md)
- [SAT reduces to PARALLEL PROCESSOR TOTAL FLOW TIME](sat-dec-poly-many-one-red-parallel-proce.md)
- [Cook–Levin theorem](../../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Crescenzi and Kann, MINIMUM PARALLEL PROCESSOR TOTAL FLOW TIME; Lenstra, Rinnooy Kan and Brucker (1977) for `m = 1`.
