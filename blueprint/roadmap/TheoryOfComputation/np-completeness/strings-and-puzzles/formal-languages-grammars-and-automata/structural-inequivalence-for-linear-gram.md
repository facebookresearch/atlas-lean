# STRUCTURAL INEQUIVALENCE FOR LINEAR GRAMMARS over a one-letter alphabet is NP-complete

The decision problem [STRUCTURAL INEQUIVALENCE FOR LINEAR GRAMMARS over a one-letter alphabet](structural-inequivalence-unary-linear-gr-3.md) belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Here NP-complete means: in NP and NP-hard, that is, every decision problem in NP reduces to it by a polynomial-time many-one reduction.

The proof has two independent parts: [STRUCTURAL INEQUIVALENCE FOR LINEAR GRAMMARS over a one-letter alphabet belongs to NP](structural-inequivalence-unary-linear-gr-4.md), and [SAT reduces to STRUCTURAL INEQUIVALENCE FOR LINEAR GRAMMARS over a one-letter alphabet](sat-dec-poly-many-one-red-structural-ine.md), a reduction in the direction from SAT to this problem. Since SAT is NP-complete and NP-hardness transfers along polynomial-time many-one reductions, the reduction gives NP-hardness.

## Depends on

- [Structural Inequivalence Unary Linear Grammars Dec](structural-inequivalence-unary-linear-gr-3.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [STRUCTURAL INEQUIVALENCE FOR LINEAR GRAMMARS over a one-letter alphabet belongs to NP](structural-inequivalence-unary-linear-gr-4.md)
- [SAT reduces to STRUCTURAL INEQUIVALENCE FOR LINEAR GRAMMARS over a one-letter alphabet](sat-dec-poly-many-one-red-structural-ine.md)
- [Cook–Levin theorem](../../cook-levin/polynomial-time-verifier-for-sat/part-08/cook-levin-sat-np-complete.md)
- [NP-hardness transfers along reductions](../../satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- Garey and Johnson (1979), [AL13], comment; Hunt, Rosenkrantz and Szymanski (1976).
