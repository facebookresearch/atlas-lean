# REGULAR EXPRESSION INEQUIVALENCE to a fixed infinite bounded language is NP-complete

Fix an alphabet size `m` and a regular expression `E₂` whose letters are all less than `m`. If the language of `E₂` is infinite and bounded, deciding inequivalence to `E₂` is NP-complete.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [REGULAR EXPRESSION INEQUIVALENCE to a fixed infinite bounded language belongs to NP](regular-expression-inequivalence-fixed-b-4.md), and [SAT reduces to REGULAR EXPRESSION INEQUIVALENCE to a fixed infinite bounded language](sat-dec-poly-many-one-red-regular-expres-2.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Regular Expression Inequivalence Fixed Bounded Dec](regular-expression-inequivalence-fixed-b-3.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [REGULAR EXPRESSION INEQUIVALENCE to a fixed infinite bounded language belongs to NP](regular-expression-inequivalence-fixed-b-4.md)
- [SAT reduces to REGULAR EXPRESSION INEQUIVALENCE to a fixed infinite bounded language](sat-dec-poly-many-one-red-regular-expres-2.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Garey and Johnson (1979), [AL9] comment; Hunt, Rosenkrantz, and Szymanski (1976).
