# REGULAR EXPRESSION INEQUIVALENCE over a one-letter alphabet is NP-complete

The decision problem `REGULAR EXPRESSION INEQUIVALENCE over a one-letter alphabet` belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [REGULAR EXPRESSION INEQUIVALENCE over a one-letter alphabet belongs to NP](regular-expression-inequivalence-unary-m.md), and [SAT reduces to REGULAR EXPRESSION INEQUIVALENCE over a one-letter alphabet](sat-dec-poly-many-one-red-regular-expres-3.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [REGULAR EXPRESSION INEQUIVALENCE over a one-letter alphabet belongs to NP](regular-expression-inequivalence-unary-m.md)
- [SAT reduces to REGULAR EXPRESSION INEQUIVALENCE over a one-letter alphabet](sat-dec-poly-many-one-red-regular-expres-3.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Garey and Johnson (1979), [AL9] comment; Stockmeyer and Meyer (1973).
