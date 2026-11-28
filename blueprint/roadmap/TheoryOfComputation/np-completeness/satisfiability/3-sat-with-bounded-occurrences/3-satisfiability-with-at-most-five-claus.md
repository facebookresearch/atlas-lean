# 3-SATISFIABILITY with at most five clauses per variable is NP-complete

The decision problem [3-SATISFIABILITY with at most five clauses per variable](three-sat-five-clauses-per-variable-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [3-SATISFIABILITY with at most five clauses per variable belongs to NP](three-sat-five-clauses-per-variable-mem.md), and [SAT reduces to 3-SATISFIABILITY with at most five clauses per variable](sat-dec-poly-many-one-red-three-sat-five.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Three Sat Five Clauses Per Variable Dec](three-sat-five-clauses-per-variable-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [3-SATISFIABILITY with at most five clauses per variable belongs to NP](three-sat-five-clauses-per-variable-mem.md)
- [SAT reduces to 3-SATISFIABILITY with at most five clauses per variable](sat-dec-poly-many-one-red-three-sat-five.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Garey and Johnson (1979), [LO2]; Tovey (1984); Kratochvíl, Savický and Tuza (1993).
