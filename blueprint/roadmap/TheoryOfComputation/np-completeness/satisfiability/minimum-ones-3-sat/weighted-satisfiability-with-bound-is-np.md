# WEIGHTED SATISFIABILITY WITH BOUND is NP-complete

The decision problem [WEIGHTED SATISFIABILITY WITH BOUND](weighted-satisfiability-with-bound-dec.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [WEIGHTED SATISFIABILITY WITH BOUND belongs to NP](weighted-satisfiability-with-bound-mem-n.md), and [SAT reduces to WEIGHTED SATISFIABILITY WITH BOUND](sat-dec-poly-many-one-red-weighted-satis.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Weighted Satisfiability With Bound Dec](weighted-satisfiability-with-bound-dec.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [WEIGHTED SATISFIABILITY WITH BOUND belongs to NP](weighted-satisfiability-with-bound-mem-n.md)
- [SAT reduces to WEIGHTED SATISFIABILITY WITH BOUND](sat-dec-poly-many-one-red-weighted-satis.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Crescenzi and Kann, MAXIMUM WEIGHTED SATISFIABILITY WITH BOUND, citing Crescenzi and Panconesi (1991); NP-hard by the reduction from SATISFIABILITY (Cook, 1971) in the module docstring.
