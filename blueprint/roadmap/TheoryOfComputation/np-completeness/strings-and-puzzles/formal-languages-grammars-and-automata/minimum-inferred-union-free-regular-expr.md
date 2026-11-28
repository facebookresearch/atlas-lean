# MINIMUM INFERRED UNION-FREE REGULAR EXPRESSION is NP-complete

The decision problem [MINIMUM INFERRED UNION-FREE REGULAR EXPRESSION](minimum-inferred-regular-expression-unio-2.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [MINIMUM INFERRED UNION-FREE REGULAR EXPRESSION belongs to NP](minimum-inferred-regular-expression-unio-3.md), and [SAT reduces to MINIMUM INFERRED UNION-FREE REGULAR EXPRESSION](sat-dec-poly-many-one-red-minimum-inferr-2-2.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Minimum Inferred Regular Expression Union Free Dec](minimum-inferred-regular-expression-unio-2.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [MINIMUM INFERRED UNION-FREE REGULAR EXPRESSION belongs to NP](minimum-inferred-regular-expression-unio-3.md)
- [SAT reduces to MINIMUM INFERRED UNION-FREE REGULAR EXPRESSION](sat-dec-poly-many-one-red-minimum-inferr-2-2.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Garey and Johnson (1979), [AL10]; Angluin (1978), Corollary 3.
