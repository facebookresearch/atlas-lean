# REGULAR EXPRESSION INEQUIVALENCE for bounded languages is NP-complete

The decision problem [REGULAR EXPRESSION INEQUIVALENCE for bounded languages](regular-expression-inequivalence-bounded-3.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [REGULAR EXPRESSION INEQUIVALENCE for bounded languages belongs to NP](regular-expression-inequivalence-bounded-4.md), and [SAT reduces to REGULAR EXPRESSION INEQUIVALENCE for bounded languages](sat-dec-poly-many-one-red-regular-expres.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Regular Expression Inequivalence Bounded Dec](regular-expression-inequivalence-bounded-3.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [REGULAR EXPRESSION INEQUIVALENCE for bounded languages belongs to NP](regular-expression-inequivalence-bounded-4.md)
- [SAT reduces to REGULAR EXPRESSION INEQUIVALENCE for bounded languages](sat-dec-poly-many-one-red-regular-expres.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Garey and Johnson (1979), [AL9] comment; Hunt, Rosenkrantz, and Szymanski (1976).
