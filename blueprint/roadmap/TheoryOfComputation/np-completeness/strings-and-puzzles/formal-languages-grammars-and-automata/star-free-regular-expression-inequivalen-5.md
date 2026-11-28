# STAR-FREE REGULAR EXPRESSION INEQUIVALENCE is NP-complete

The decision problem [STAR-FREE REGULAR EXPRESSION INEQUIVALENCE](star-free-regular-expression-inequivalen-3.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [STAR-FREE REGULAR EXPRESSION INEQUIVALENCE belongs to NP](star-free-regular-expression-inequivalen-4.md), and [SAT reduces to STAR-FREE REGULAR EXPRESSION INEQUIVALENCE](sat-dec-poly-many-one-red-star-free-regu.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Star Free Regular Expression Inequivalence Dec](star-free-regular-expression-inequivalen-3.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [STAR-FREE REGULAR EXPRESSION INEQUIVALENCE belongs to NP](star-free-regular-expression-inequivalen-4.md)
- [SAT reduces to STAR-FREE REGULAR EXPRESSION INEQUIVALENCE](sat-dec-poly-many-one-red-star-free-regu.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Garey and Johnson (1979), [AL9] comment; Hunt, Rosenkrantz, and Szymanski (1976); Stockmeyer and Meyer (1973).
