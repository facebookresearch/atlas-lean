# DIRECTED OPTIMAL LINEAR ARRANGEMENT is NP-complete

The decision problem [DIRECTED OPTIMAL LINEAR ARRANGEMENT](directed-optimal-linear-arrangement-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [DIRECTED OPTIMAL LINEAR ARRANGEMENT belongs to NP](directed-optimal-linear-arrangement-mem.md), and [SAT reduces to DIRECTED OPTIMAL LINEAR ARRANGEMENT](sat-dec-poly-many-one-red-directed-optim.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Directed Optimal Linear Arrangement Dec](directed-optimal-linear-arrangement-dec.md)
- [NP-complete decision problems](../../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [DIRECTED OPTIMAL LINEAR ARRANGEMENT belongs to NP](directed-optimal-linear-arrangement-mem.md)
- [SAT reduces to DIRECTED OPTIMAL LINEAR ARRANGEMENT](sat-dec-poly-many-one-red-directed-optim.md)
- [Cook–Levin theorem](../../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Garey and Johnson (1979), [GT43]; Even and Shiloach (1975).
