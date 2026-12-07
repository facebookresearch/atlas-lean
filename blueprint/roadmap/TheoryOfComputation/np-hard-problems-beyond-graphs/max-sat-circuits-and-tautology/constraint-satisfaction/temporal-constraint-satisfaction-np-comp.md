# TEMPORAL CONSTRAINT SATISFACTION is NP-complete

The decision problem TEMPORAL CONSTRAINT SATISFACTION belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [TEMPORAL CONSTRAINT SATISFACTION belongs to NP](temporal-constraint-satisfaction-mem-np.md), and [SAT reduces to TEMPORAL CONSTRAINT SATISFACTION](sat-dec-poly-many-one-red-temporal-const.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Temporal Constraint Satisfaction Dec](temporal-constraint-satisfaction-dec.md)
- [NP-complete decision problems](../../../structural-complexity/time-and-space-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [TEMPORAL CONSTRAINT SATISFACTION belongs to NP](temporal-constraint-satisfaction-mem-np.md)
- [SAT reduces to TEMPORAL CONSTRAINT SATISFACTION](sat-dec-poly-many-one-red-temporal-const.md)
- [Cook–Levin theorem](../../../structural-complexity/cook-levin-and-np-theory/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../k-sat-and-monotone-satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- R. Dechter, I. Meiri, and J. Pearl, "Temporal constraint networks", Artificial Intelligence 49 (1991), 61-95, doi:10.1016/0004-3702(91)90006-6, Section 2 (TCSP) and Theorem 4.1 (deciding consistency of a TCSP is NP-hard; credited there to E. Davis, private communication, 1989).
